"""5분 경제 · 블로그 오토 데일리 — 네이버 경제뉴스 수집 + 그래픽 제목 백엔드.

- GET  /api/load         : 3시간 이내 캐시가 있으면 즉시, 없으면 새로 수집해 저장 후 반환
- POST /api/refresh      : 지금 네이버 뉴스를 다시 수집해 latest_briefing.json 갱신
- GET  /api/graphic      : 종류별 그래픽 제목 PNG (kind=title | kind=item&sec=..&idx=..)
- GET  /api/proxy-image  : 인포그래픽 이미지 프록시(핫링크 차단 대응, 호스트 화이트리스트)

수집은 네이버 뉴스 섹션/목록 HTML·댓글 수 API·네이버 뉴스 검색 [그래픽] 과
연합뉴스 그래픽 목록만 사용한다(로그인 불필요).
섹션은 헤드라인 → 경제 → 금융 → 증권 → 글로벌 경제 → 부동산 → 그래픽 데일리 순이다.

- 헤드라인: 네이버 경제 섹션(101)의 헤드라인 블록만 쓴다(목록 기사로 채우지 않는다).
- 경제(263)·금융(259)·증권(258)·글로벌(262)·부동산(260): 각자 자기 섹션 목록만 훑고,
  댓글 10개 이상(+) 기사를 먼저, 그다음 모자란 만큼 댓글 적은 기사로 채운다.
- 정렬: FOMC·미국경제 1순위 → 댓글 10+ → 12시간 안쪽 → 댓글 많은 순.
- 정치 기사(당·정치인·국회·탄핵·선거 등 분란 소지)는 싣지 않는다.
"""
from __future__ import annotations

import html as htmlmod
import io
import json
import os
import re
import threading
import time
import zipfile
import zlib
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from difflib import SequenceMatcher
from pathlib import Path
from urllib.parse import unquote, urlsplit

import requests
from flask import Flask, Response, jsonify, request

app = Flask(__name__)

KST = timezone(timedelta(hours=9))
DATA_DIR = Path(os.environ.get("DATA_DIR") or ".")
BRIEF_FILE = DATA_DIR / "latest_briefing.json"

CACHE_HOURS = 3
UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36")

# (key, 한글 라벨, 네이버 섹션2 id)
# 101(경제)의 하위 섹션 id는 네이버 뉴스 좌측 내비게이션으로 확인한 값이다.
#   259 금융 · 258 증권 · 260 부동산 · 262 글로벌 경제 · 263 경제 일반
SECTIONS = [
    ("economy", "경제", "263"),
    ("finance", "금융", "259"),
    ("stock", "증권", "258"),
    ("global", "글로벌 경제", "262"),
    ("realestate", "부동산", "260"),
]
SECTION_LABEL = {"headline": "헤드라인"}
SECTION_LABEL.update({k: label for k, label, _ in SECTIONS})

MIN_COMMENTS = 10          # 네이버 뉴스의 '댓글 10+' 기준
PER_SECTION_LIMIT = 12     # 섹션당 싣는 기사 수 상한
WINDOW_HOURS = 12          # 우선 선별 구간
EXTENDED_HOURS = 26        # 새벽 보충 구간 (12시간 내 기사가 적을 때)
SCAN_PER_SECTION = 420     # 섹션당 댓글 수 조회 표본 상한
LIST_WORKERS = 48          # 목록 페이지 병렬 수
COMMENT_WORKERS = 160      # 댓글 수 조회 병렬 수
OLDER_SCAN_RATIO = 0.22    # 표본 중 12시간 밖(어제·하루치) 기사 비중
FOMC_CAP = 4               # 섹션마다 FOMC·미국경제로 맨 위에 올리는 최대 건수
FOMC_MIN_COMMENTS = 3      # FOMC 기사를 맨 위로 올리려면 최소 이만큼의 댓글이 붙어야 한다
GRAPHIC_LIMIT = 16         # 그래픽 데일리 최대 건수(연합뉴스 + 네이버 검색 [그래픽] 합계)
GRAPHIC_MIN = 3            # 모자랄 때 24시간 밖까지 보충하는 기준
MIN_FILL = 8               # (참고) 댓글 10+ 가 모자라면 섹션을 이만큼은 채운다
CM_CACHE_TTL = 25 * 60     # 댓글 수 재사용 시간(초) — 연달아 새로고침해도 같은 값을 쓴다

HASHTAGS = ["경제신문", "경제뉴스", "세계경제", "글로벌경제", "증시", "부동산",
            "헤드라인", "뉴스", "평일신문", "암호화폐", "코인", "미라클모닝", "비트코인"]

NOTICE = [
    "비상업 / 비광고 / 비수익",
    "광고 X | 수익 X | 취미 O",
    "상업적 이용 없이 오직 개인 관심사 정리 차원에서 작성된 콘텐츠 입니다.",
]

WEEKDAYS = ["월요일", "화요일", "수요일", "목요일", "금요일", "토요일", "일요일"]

_tls = threading.local()


def _session() -> requests.Session:
    s = getattr(_tls, "s", None)
    if s is None:
        s = requests.Session()
        s.headers.update({"User-Agent": UA, "Accept-Language": "ko-KR,ko;q=0.9"})
        _tls.s = s
    return s


def _get(url: str, timeout: float = 6.0, referer: str | None = None, retries: int = 1) -> str:
    headers = {}
    if referer:
        headers["Referer"] = referer
    last: Exception | None = None
    for _ in range(retries + 1):
        try:
            r = _session().get(url, headers=headers, timeout=timeout)
            if r.status_code == 200:
                r.encoding = r.encoding or "utf-8"
                return r.text
            last = RuntimeError("HTTP %s" % r.status_code)
        except Exception as exc:  # noqa: BLE001 - 네트워크 예외는 모두 같은 취급
            last = exc
    raise last or RuntimeError("fetch failed")


def _clean(text: str) -> str:
    text = htmlmod.unescape(text or "")
    text = re.sub(r"<[^>]+>", " ", text)
    text = text.replace("\u200b", "").replace("\xa0", " ")
    return re.sub(r"\s+", " ", text).strip()


# ---------------------------------------------------------------- 기사 성격
# 성호님 지시(2026-12-10): "정치적인건 제외하고 분란날 수 있으니 FOMC와 미국경제가 1순위".
# 판단은 제목(과 목록 요약)만으로 한다 — 본문까지 받으면 수집 시간이 두 배가 되고,
# 분란 기사는 대개 제목에 당·정치인·국회·탄핵 같은 표지가 드러난다.

# 정치·분란 기사 표지 (제목에 하나라도 있으면 싣지 않는다)
# 흔한 단어·이름 속 글자가 걸리지 않도록 경계를 꼭 맞춘다(예: '홍지선'의 지선, '최저여야'의 여야).
_POLITICAL_TITLE = re.compile(
    r"국민의힘|국힘|더불어민주당|민주당|조국혁신당|개혁신당|정의당|진보당|기본소득당|"
    r"여당|야당|(?<![가-힣])여야|원내대표|당대표|비상대책위|전당대회|공천|(?<![가-힣])경선|"
    r"국회의원|국회\s*(?:본회의|상임위|법사위|운영위|국방위|과방위|정무위|기재위|청문회)|"
    r"국정감사|국정조사|후보자\s*청문회|장관\s*청문회|"
    r"탄핵|특검|공수처|내란|계엄|개헌|필리버스터|사면복권|특별사면|"
    r"대통령실|청와대|(?<!\S)[與野靑](?!\S)|"
    r"[李李尹文朴]\s*대통령|(?:이재명|윤석열|문재인|박근혜)\s*대통령|(?:이|윤|문|박)\s*대통령|"
    r"^[李李尹文朴]\s|(?<![가-힣])[李李尹文朴](?=\s*[\"'“”‘’\[])|"
    r"대선|총선|(?<![가-힣])지선|보궐선거|여론조사|지지율|정당\s*지지도|국정수행|국정\s*지지도|정치권|정쟁|범여권|범야권|"
    r"친문|친윤|"
    r"민주노총|민노총|전교조|노동자대회|촛불집회|반정부|"
    r"이재명|윤석열|한동훈|한준호|조희대|김형연|곽상언|최강욱|홍준표|이준석|안철수|"
    r"정청래|추미애|김건희|김혜경|이진숙|진중권|"
    r"김정은|탄도미사일|북한\s*미사일|미사일\s*발사|핵실험|오물풍선|대북 확성기"
)

# 요약(lede)은 아주 노골적인 정치 표지만 본다 — 경제 기사 요약에 "국회" 한마디로
# 통째로 빠지는 일을 막기 위해서다.
_POLITICAL_LEDE = re.compile(r"탄핵|특검|계엄|내란|국민의힘|더불어민주당|대통령실")

# 외국 정상을 다루는 기사는 '대통령'만으로 정치라 하지 않는다(관세·미국경제는 1순위 대상).
_FOREIGN_LEADER = re.compile(r"트럼프|바이든|시진핑|푸틴|美 대통령|미국 대통령|마크롱|이시바")
_KOR_PRESIDENT = re.compile(r"[李李尹文朴]\s*대통령|(?:이재명|윤석열|문재인|박근혜)\s*대통령|"
                            r"(?:이|윤|문|박)\s*대통령|대통령실|대통령직|청와대")


def is_political_article(title: str, subtitle: str = "") -> bool:
    """당·정치인·국회·탄핵·선거 중심의 분란 기사인가."""
    t = _clean(title)
    if not t:
        return False
    if _KOR_PRESIDENT.search(t) and not _FOREIGN_LEADER.search(t):
        return True
    if _POLITICAL_TITLE.search(t):
        return True
    s = _clean(subtitle)
    if s and _POLITICAL_LEDE.search(s):
        return True
    return False


# FOMC·미국경제 표지 (있으면 섹션 맨 위로 올린다)
_FOMC_RE = re.compile(
    r"FOMC|연방공개시장위원회|연준|연방준비제도|연방준비은행|\bFED\b|파월|점도표|베이지북|"
    r"미국 기준금리|미 기준금리|美 기준금리|미국 금리|美 금리|"
    r"미국 경제|美 경제|미국 물가|美 물가|미국 소비자물가|美 소비자물가|"
    r"\bCPI\b|\bPCE\b|비농업|고용보고서|미국 실업률|미 실업률|"
    r"미국 국채|美 국채|미 국채|국채금리|달러인덱스|달러 강세|달러 약세|"
    r"미국 경기|美 경기|미국 소비|美 소비|미국 GDP|美 GDP", re.I)
_TRUMP_ECON = re.compile(r"트럼프")
_TRUMP_ECON_CTX = re.compile(r"관세|무역|감세|규제|연준|경제|금리|물가|환율")
_US_RATE = re.compile(r"(?:미국|美|연준|\bFED\b|파월)[^.]{0,25}금리(?:인상|인하|동결|" 
                      r"올리|내리|동결)", re.I)


def is_fomc_us_macro(title: str, subtitle: str = "") -> bool:
    """FOMC·연준·미국 물가·고용처럼 미국 경제 핵심 기사인가."""
    t = _clean(title)
    if not t:
        return False
    if _FOMC_RE.search(t) or _US_RATE.search(t):
        return True
    if _TRUMP_ECON.search(t) and _TRUMP_ECON_CTX.search(t):
        return True
    s = _clean(subtitle)
    return bool(s and _FOMC_RE.search(s))


# ---------------------------------------------------------------- 시간 파싱

def parse_date_text(raw: str, now: datetime) -> datetime | None:
    t = (raw or "").replace("\t", " ").strip()
    if not t:
        return None
    m = re.match(r"^(\d+)\s*분\s*전", t)
    if m:
        return now - timedelta(minutes=int(m.group(1)))
    m = re.match(r"^(\d+)\s*시간\s*전", t)
    if m:
        return now - timedelta(hours=int(m.group(1)))
    m = re.match(r"^(\d+)\s*일\s*전", t)
    if m:
        return now - timedelta(days=int(m.group(1)))
    if "방금" in t:
        return now
    m = re.match(r"^(\d{4})\.(\d{1,2})\.(\d{1,2})\.?\s*(오전|오후)?\s*(\d{1,2})?:?(\d{2})?", t)
    if m:
        y, mo, d = int(m.group(1)), int(m.group(2)), int(m.group(3))
        hh, mm = int(m.group(5) or 0), int(m.group(6) or 0)
        if m.group(4) == "오후" and hh < 12:
            hh += 12
        if m.group(4) == "오전" and hh == 12:
            hh = 0
        try:
            return datetime(y, mo, d, hh, mm, tzinfo=KST)
        except ValueError:
            return None
    m = re.match(r"^(\d{2})-(\d{2})\s+(\d{1,2}):(\d{2})", t)
    if m:
        mo, d, hh, mm = (int(x) for x in m.groups())
        try:
            dt = datetime(now.year, mo, d, hh, mm, tzinfo=KST)
            if dt > now + timedelta(days=1):
                dt = dt.replace(year=now.year - 1)
            return dt
        except ValueError:
            return None
    m = re.match(r"^(\d{4})-(\d{2})-(\d{2})[T ](\d{2}):(\d{2})", t)
    if m:
        y, mo, d, hh, mm = (int(x) for x in m.groups())
        try:
            return datetime(y, mo, d, hh, mm, tzinfo=KST)
        except ValueError:
            return None
    return None


def ago_label(published: datetime, now: datetime) -> str:
    mins = max(0, int((now - published).total_seconds() // 60))
    if mins < 1:
        return "방금 전"
    if mins < 60:
        return "%d분 전" % mins
    hours = mins // 60
    if hours < 24:
        return "%d시간 전" % hours
    return "%d일 전" % (hours // 24)


# ---------------------------------------------------------------- 목록 수집

_ARTICLE_RE = re.compile(r"mnews/article/(\d+)/(\d+)")
_SEC2_RE = re.compile(r"section2_id&#034;:&#034;(\d+)")


def _sec2(chunk: str) -> str:
    """목록 HTML의 기사 태그에서 네이버가 붙인 섹션2 id(예: 260 부동산)."""
    m = _SEC2_RE.search(chunk)
    return m.group(1) if m else ""


def parse_new_list(page: str) -> list[dict]:
    """새 UI 목록(섹션/속보·최신순)의 <li class="sa_item"> 블록 파싱."""
    out: list[dict] = []
    for chunk in page.split("<li class=\"sa_item")[1:]:
        m = _ARTICLE_RE.search(chunk)
        if not m:
            continue
        title = re.search(r"class=\"sa_text_strong\"[^>]*>(.*?)</strong>", chunk, re.S)
        if not title:
            continue
        lede = re.search(r"class=\"sa_text_lede\"[^>]*>(.*?)</div>", chunk, re.S)
        press = re.search(r"class=\"sa_text_press\"[^>]*>(.*?)</div>", chunk, re.S)
        when = re.search(r"class=\"sa_text_datetime[^\"]*\"[^>]*>(.*?)</div>", chunk, re.S)
        out.append({
            "oid": m.group(1),
            "aid": m.group(2),
            "title": _clean(title.group(1)),
            "lede": _clean(lede.group(1)) if lede else "",
            "press": _clean(press.group(1)) if press else "",
            "when": _clean(when.group(1)) if when else "",
            "sec2": _sec2(chunk),
        })
    return out


def parse_old_list(page: str) -> list[dict]:
    """구 UI 목록(list.naver, 제목형)의 기사 항목 파싱."""
    out: list[dict] = []
    start = page.find("list_body newsflash_body")
    body = page[start:] if start > 0 else page
    for chunk in re.split(r"<li[\s>]", body):
        m = _ARTICLE_RE.search(chunk)
        if not m:
            continue
        anchor = re.search(r"mnews/article/\d+/\d+[^>]*>\s*(.*?)</a>", chunk, re.S)
        when = re.search(r"class=\"date[^\"]*\"[^>]*>\s*([^<]+)", chunk)
        if not (anchor and when):
            continue
        press = re.search(r"class=\"writing\">([^<]+)", chunk)
        lede = re.search(r"class=\"lede\">(.*?)</span>", chunk, re.S)
        out.append({
            "oid": m.group(1),
            "aid": m.group(2),
            "title": _clean(anchor.group(1)),
            "lede": _clean(lede.group(1)) if lede else "",
            "press": _clean(press.group(1)) if press else "",
            "when": when.group(1).strip(),
            "sec2": _sec2(chunk),
        })
    return out


def headline_candidates(page: str) -> list[dict]:
    """경제 섹션 홈의 헤드라인 5개."""
    out = []
    mark = page.find("_SECTION_HEADLINE_LIST")
    block = page[mark:] if mark > 0 else page
    for chunk in block.split("<li class=\"sa_item _SECTION_HEADLINE")[1:6]:
        m = _ARTICLE_RE.search(chunk)
        title = re.search(r"class=\"sa_text_strong\"[^>]*>(.*?)</strong>", chunk, re.S)
        if not (m and title):
            continue
        lede = re.search(r"class=\"sa_text_lede\"[^>]*>(.*?)</div>", chunk, re.S)
        press = re.search(r"class=\"sa_text_press\"[^>]*>(.*?)</div>", chunk, re.S)
        out.append({
            "oid": m.group(1),
            "aid": m.group(2),
            "title": _clean(title.group(1)),
            "lede": _clean(lede.group(1)) if lede else "",
            "press": _clean(press.group(1)) if press else "",
            "when": "",
        })
    return out[:5]


def article_url(oid: str, aid: str) -> str:
    return "https://n.news.naver.com/mnews/article/%s/%s" % (oid, aid)


# ---------------------------------------------------------------- 중복 기사 제거
# 통신사 송고 기사를 여러 매체가 받아 쓰면 (oid, aid)가 달라도 같은 기사가 두 번 들어온다.
# 제목 앞머리 꼬리표([속보]·[단독]·[종합] 등)와 문장부호를 걷어낸 제목 +
# 제목이 거의 같은지(SequenceMatcher·공통 단어)로 브리핑 전체를 한 번만 통과시킨다.

_TAG_PREFIX = re.compile(r"^\s*(?:[\[\(【][^\]\)】]{1,16}[\]\)】]\s*)+")
_TAG_INLINE = re.compile(r"[\[\(【]\s*(?:종합(?:\d보)?|속보|상보|[1-3]보|단독|그래픽|특징주|영상|포토|"
                         r"인포그래픽|사설|칼럼|기고|인터뷰|현장|분석)\s*[\]\)】]")
_CREDIT_TAIL = re.compile(r"\s*(?:[-–|]\s*)?(?:연합뉴스|뉴시스|뉴스1)\s*$")
_WORD_RE = re.compile(r"[0-9]+[가-힣]+|[가-힣]+[0-9]+|[가-힣]{2,}|[a-z]{2,}|[0-9]{2,}")
_STOP_WORDS = {"속보", "단독", "종합", "기자", "사진", "영상", "관련", "이번", "오늘",
                "내일", "지난", "대한", "위한", "통해", "따라", "그리고", "하지만"}


def normalize_title(title: str) -> str:
    """제목 비교용 정규화 — 꼬리표·문장부호·공백 제거."""
    t = _clean(title).lower()
    prev = None
    while prev != t:
        prev = t
        t = _TAG_PREFIX.sub("", t)
        t = _TAG_INLINE.sub(" ", t)
    t = _CREDIT_TAIL.sub("", t)
    return re.sub(r"[^0-9a-z가-힣]+", "", t)


def title_tokens(title: str) -> set[str]:
    """제목의 뜻 있는 단어(2자 이상) 집합."""
    t = _TAG_INLINE.sub(" ", _clean(title).lower())
    t = _TAG_PREFIX.sub("", t)
    return {w for w in _WORD_RE.findall(t) if w not in _STOP_WORDS}


# ---- 토픽(같은 사건) 중복 판정 -------------------------------------------
# URL·제목이 달라도 같은 사건을 여러 매체가 쓰면 제목의 핵심 낱말과 글자 2-gram이
# 크게 겹친다(예: 트럼프 주한미군 발언, 한은 지방이전, 실손보험료 인상).
# 조사(은/는/이/가…)와 흔한 수식어·숫자 단위를 걷어낸 '토픽 낱말'로 비교한다.

_TOPIC_WORD_RE = re.compile(r"[0-9]+[가-힣]+|[가-힣]+[0-9]+|[가-힣]{2,}|[a-z]{2,}|[0-9]{2,}")
_NUM_UNIT_RE = re.compile(
    r"\d+(?:\.\d+)?\s*(?:년간|개월간|개월|년|월|일간|일|시간|분|초|주간|조원|억원|만원|천원|원|"
    r"명|개|곳|배|%|포인트|선|달러|조|억|만)")
_PARTICLE_SUFFIXES = sorted({
    "에서는", "으로서", "으로써", "이라는", "이라고", "까지는", "부터는", "에서도", "으로는",
    "에게서", "에게", "한테", "에서", "으로", "까지", "부터", "보다", "처럼", "같이",
    "라는", "라며", "하며", "이고", "이며", "하고", "해서", "은", "는", "이", "가",
    "을", "를", "의", "에", "로", "와", "과", "도", "만", "나", "께", "서", "때",
}, key=len, reverse=True)
_TOPIC_CANON = [("한국은행", "한은"), ("연방준비제도", "연준"), ("연방준비위원회", "연준"),
                ("연방준비은행", "연준"), ("미연준", "연준"), ("도널드", ""),
                ("산타 랠리", "산타랠리"), ("주한 미군", "주한미군"), ("지방 이전", "지방이전"),
                ("정년 연장", "정년연장"), ("실손 보험료", "실손보험료"), ("기준 금리", "기준금리"),
                ("가계 부채", "가계부채"), ("소비자 물가", "소비자물가"), ("최저 임금", "최저임금"),
                ("국민 연금", "국민연금"), ("건강 보험", "건강보험"), ("전세 사기", "전세사기"),
                ("삼전닉스", "삼성전자"), ("만전자", "삼성전자"),
                ("미·중", "미중"), ("한·미", "한미")]
# 같은 사건 판정에 힘이 없는 흔한 수식어·기사 꼬리표
_TOPIC_GENERIC = {
    "속보", "단독", "종합", "상보", "기자", "사진", "영상", "포토", "인터뷰", "현장", "분석",
    "관련", "이번", "오늘", "내일", "지난", "대한", "위한", "통해", "따라", "그리고", "하지만",
    "발언", "논란", "입장", "반응", "공개", "발표", "결정", "확정", "검토", "가능성", "우려",
    "기대", "전망", "상승", "하락", "급등", "급락", "최대", "최저", "확인", "추진", "강화",
    "확대", "축소", "시행", "적용", "마련", "지원", "운영", "조사", "가운데", "이날", "당시",
    "현재", "올해", "내년", "지난해", "내달", "이달", "상반기", "하반기", "분기", "있다",
    "없다", "한다", "된다", "이다", "됐다", "이후", "앞두고", "놓고", "위해", "대비",
    "대상", "수준", "규모", "가능", "필요", "의미", "사실", "문제", "상황", "계획", "방안",
    "대책", "기준", "결과", "내용", "경우", "때문", "정도", "예정", "예상", "기록", "돌파",
    "유지", "반등", "회복", "증가", "감소", "최고", "왜", "인지", "무슨", "어떻게", "비교",
    "사람", "이유", "다시", "모든", "자료", "vs", "sk", "ai",
}
# 여러 기사에 흔히 등장해 그것만으로는 같은 사건이라 하기 어려운 낱말
_TOPIC_BROAD = {"트럼프", "미국", "한국", "중국", "정부", "국내", "해외", "코스피", "증시",
                "대통령", "시장", "기업", "은행", "경제", "투자", "주식", "수출", "내년", "올해"}


def _topic_prep(title: str) -> str:
    t = _clean(title).lower()
    for a, b in _TOPIC_CANON:
        t = t.replace(a, b)
    t = _TAG_INLINE.sub(" ", t)
    t = _TAG_PREFIX.sub("", t)
    return t


def _strip_particle(word: str) -> str:
    for suf in _PARTICLE_SUFFIXES:
        if word.endswith(suf) and len(word) - len(suf) >= 2:
            return word[:-len(suf)]
    return word


def topic_tokens(title: str) -> set[str]:
    """같은 사건 판정용 핵심 낱말 — 조사·수식어·숫자 단위를 걷어낸다."""
    t = _NUM_UNIT_RE.sub(" ", _topic_prep(title))
    out: set[str] = set()
    for raw in _TOPIC_WORD_RE.findall(t):
        subs = [raw]
        hang = re.findall(r"[가-힣]{2,}", raw)
        if hang and hang[0] != raw:
            subs.append(hang[0])            # 60만전자 → 만전자 처럼 꼬리 낱말도 본다
        for ww in subs:
            base = _strip_particle(ww)
            if len(base) < 2 or base in _STOP_WORDS or base in _TOPIC_GENERIC or base.isdigit():
                continue
            out.add(base)
    return out


def char_bigrams(norm: str) -> set[str]:
    return {norm[i:i + 2] for i in range(len(norm) - 1)} if len(norm) > 1 else set()


def _bigram_dice(a: set[str], b: set[str]) -> float:
    if not a or not b:
        return 0.0
    return 2.0 * len(a & b) / (len(a) + len(b))


def _topic_shared(ta: set[str], tb: set[str]) -> set[str]:
    """두 토픽 낱말 집합의 공통 낱말 — 한 글자 차이 합성어(지방이전↔지방이전설)도 포함."""
    shared = set(ta & tb)
    for a in ta - shared:
        if len(a) < 3:
            continue
        for b in tb - shared:
            if len(b) >= 3 and abs(len(a) - len(b)) <= 1 and (a in b or b in a):
                shared.add(a if len(a) <= len(b) else b)
                break
    return shared


def _topic_match(na: str, ta: set[str], ba: set[str],
                 nb: str, tb: set[str], bb: set[str]) -> bool:
    """제목 두 개가 같은 사건·이슈를 다루는가."""
    if not na or not nb:
        return False
    shared = _topic_shared(ta, tb)
    if not shared:
        return False
    strong = {t for t in shared if t not in _TOPIC_BROAD}
    cover = len(shared) / float(min(len(ta), len(tb)) or 1)
    dice = _bigram_dice(ba, bb)
    if len(shared) >= 3 and (len(strong) >= 2 or cover >= 0.5):
        return True
    if len(strong) >= 2 and cover >= 0.45:
        return True
    if len(strong) >= 1 and len(shared) >= 2:
        return True
    if any(len(t) >= 4 for t in strong):    # 실손보험료·주한미군·정년연장 같은 핵심 합성어 하나만 겹춰도
        return True
    if len(strong) >= 2 and dice >= 0.28:
        return True
    if len(strong) >= 1 and dice >= 0.42:
        return True
    if len(shared) >= 1 and dice >= 0.55:
        return True
    return False


def _title_sig(title: str) -> tuple[str, set[str], set[str], set[str]]:
    nt = normalize_title(title)
    return nt, title_tokens(title), topic_tokens(title), char_bigrams(nt)


def _titles_same_topic(sig_a: tuple, sig_b: tuple) -> bool:
    na, ta, tta, ba = sig_a
    nb, tb, ttb, bb = sig_b
    return _titles_match(na, ta, nb, tb) or _topic_match(na, tta, ba, nb, ttb, bb)


def _titles_match(na: str, ta: set[str], nb: str, tb: set[str]) -> bool:
    """정규화 제목 두 개가 같은 기사로 봐도 될 만큼 붙어 있는가."""
    if not na or not nb:
        return False
    if na == nb:
        return True
    shorter, longer = (na, nb) if len(na) <= len(nb) else (nb, na)
    if len(shorter) >= 12 and shorter in longer:
        return True
    if SequenceMatcher(None, na, nb).ratio() >= 0.72:
        return True
    shared = ta & tb
    if len(shared) >= 3 and len(shared) / float(min(len(ta), len(tb)) or 1) >= 0.6:
        return True
    if len(shared) >= 4 and SequenceMatcher(None, na, nb).ratio() >= 0.5:
        return True
    return False


def canonical_url(url: str) -> str:
    """같은 기사 주소를 하나로 — 프로토콜·쿼리·프래그먼트·모바일 호스트 차이 제거."""
    u = (url or "").strip()
    if not u:
        return ""
    u = u.split("#", 1)[0].split("?", 1)[0].lower()
    u = re.sub(r"^https?://", "", u)
    u = re.sub(r"^m\.news\.naver\.com", "n.news.naver.com", u)
    u = re.sub(r"^m\.yna\.co\.kr", "www.yna.co.kr", u)
    return u.rstrip("/")


class DedupeIndex:
    """브리핑 한 부에 같은 기사·같은 이야기가 두 번 실리지 않게 하는 색인.

    (oid, aid) · 정규화 URL · 정규화 제목 · 이미지 주소 · 제목 유사도와
    토픽(같은 사건) 판정으로 걸러 낸다.
    """

    def __init__(self) -> None:
        self.ids: set[tuple[str, str]] = set()
        self.urls: set[str] = set()
        self.images: set[str] = set()
        self.titles: list[tuple[str, set[str]]] = []
        self.sigs: list[tuple[str, set[str], set[str], set[str]]] = []

    def duplicate(self, item: dict) -> bool:
        oid = str(item.get("oid") or "")
        aid = str(item.get("aid") or "")
        if oid and aid and (oid, aid) in self.ids:
            return True
        url = canonical_url(item.get("url") or "")
        if url and url in self.urls:
            return True
        image = (item.get("image") or "").strip()
        if image and image in self.images:
            return True
        title = item.get("title") or ""
        sig = _title_sig(title)
        if not sig[0]:
            return False
        for sig2 in self.sigs:
            if _titles_same_topic(sig, sig2):
                return True
        return False

    def add(self, item: dict) -> None:
        oid = str(item.get("oid") or "")
        aid = str(item.get("aid") or "")
        if oid and aid:
            self.ids.add((oid, aid))
        url = canonical_url(item.get("url") or "")
        if url:
            self.urls.add(url)
        image = (item.get("image") or "").strip()
        if image:
            self.images.add(image)
        sig = _title_sig(item.get("title") or "")
        if sig[0]:
            self.titles.append((sig[0], sig[1]))
            self.sigs.append(sig)


class TopicClusters:
    """후보 기사를 같은 사건(토픽)으로 묶는 유니온-파인드.

    같은 사건을 다룬 기사가 여러 섹션·여러 매체에 흩어져 있어도 한 묶음으로
    모으고, 그중 대표 1건(최다 댓글 → 최신)만 남기기 위한 것이다.
    """

    def __init__(self) -> None:
        self.parent: list[int] = []
        self.items: list[dict] = []
        self.sigs: list[tuple[str, set[str], set[str], set[str]]] = []
        self._by_key: dict[str, list[int]] = {}

    def find(self, x: int) -> int:
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def union(self, a: int, b: int) -> None:
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            self.parent[rb] = ra

    def add(self, item: dict) -> int:
        idx = len(self.items)
        self.items.append(item)
        self.parent.append(idx)
        sig = _title_sig(item.get("title") or "")
        self.sigs.append(sig)
        nt, _tk, tt, _bg = sig
        keys: set[str] = set(tt)
        # 합성어 꼬리(지방이전↔지방이전설, 실손보험↔실손보험료)를 잡기 위한 앞 3글자 색인
        for tok in tt:
            if len(tok) >= 4:
                keys.add("~" + tok[:3])
        cands: set[int] = set()
        for k in keys:
            for other in self._by_key.get(k, []):
                cands.add(other)
        for k in keys:
            self._by_key.setdefault(k, []).append(idx)
        if not nt:
            return idx
        for other in sorted(cands):
            if self.find(idx) == self.find(other):
                continue
            if _titles_same_topic(sig, self.sigs[other]):
                self.union(idx, other)
        return idx

    def representatives(self) -> dict[int, int]:
        """묶음(루트)별 대표 기사 인덱스 — 댓글 최다 → 최신."""
        best: dict[int, tuple[float, int]] = {}
        for i, item in enumerate(self.items):
            root = self.find(i)
            cmt = item.get("comments")
            cmt_v = float(cmt) if cmt is not None else -1.0
            try:
                ts = float(item["_dt"].timestamp())
            except Exception:
                ts = 0.0
            score = (cmt_v, ts)
            if root not in best or score > best[root][0]:
                best[root] = (score, i)
        return {root: pair[1] for root, pair in best.items()}


# ---------------------------------------------------------------- 그래픽 데일리

YNA_GRAPHIC_URL = "https://www.yna.co.kr/graphic/index"

# 경제·산업·금융·생활 통계 쪽 그래픽을 먼저 싣기 위한 가산점 단어
ECON_WORDS = ("경제", "금리", "물가", "증시", "주가", "코스피", "코스닥", "환율", "원화", "달러",
              "수출", "수입", "무역", "부동산", "집값", "전세", "월세", "아파트", "분양",
              "소비", "고용", "일자리", "실업", "임금", "연봉", "세금", "예산", "재정", "채무",
              "GDP", "성장률", "가격", "반도체", "자동차", "조선", "배터리", "에너지", "유가",
              "통계", "지수", "비율", "추이", "현황", "전망", "혼인", "출산", "인구")

# 그래픽 데일리에 싣는 '경제 그래픽' 판정용 낱말 — 정치·사회·연예 그래픽을 거른다.
GRAPHIC_ECON_WORDS = ECON_WORDS + (
    "근로", "정년", "노동", "인건비", "최저임금", "대출", "가계부채", "보험", "연금", "국민연금",
    "건강보험", "세수", "공시", "실적", "매출", "영업이익", "순이익", "수주", "무역수지",
    "경상수지", "소비자물가", "생산자물가", "기준금리", "국채", "회사채", "예금", "적금", "카드",
    "간편결제", "전기요금", "가스요금", "유류", "휘발유", "집세", "매매", "청약", "재개발",
    "재건축", "토지", "상가", "오피스", "임대", "보증금", "입주", "미분양", "공급", "착공",
    "허가", "양도세", "종부세", "재산세", "취득세", "상속세", "증여세", "관세", "FTA",
    "기업", "공장", "생산", "가동률", "재고", "주문", "설비", "배당", "자사주", "공매도",
    "상장", "IPO", "환율", "원달러", "엔화", "위안화", "유로", "금값", "은값", "원자재",
    "원유", "천연가스", "석탄", "전력", "발전", "신재생", "태양광", "풍력", "원전", "수소",
    "이차전지", "반도체", "디스플레이", "휴대폰", "가전", "바이오", "제약", "화학", "철강",
    "유통", "면세", "백화점", "마트", "온라인", "플랫폼", "게임", "콘텐츠", "항공", "해운",
    "물류", "택배", "운임", "유가", "유류비", "버스", "지하철", "요금", "통신비", "주거비",
    "생활비", "가계", "가구", "자산", "부채", "저축", "투자", "펀드", "주식", "채권", "달러"
)


def is_economic_graphic(title: str) -> bool:
    """그래픽 제목이 경제·산업·금융·부동산·노동 통계 쪽인가."""
    t = _clean(title)
    if not t:
        return False
    if is_fomc_us_macro(t):
        return True
    return any(w.lower() in t.lower() for w in GRAPHIC_ECON_WORDS)

# 네이버 뉴스 검색 — 2026-12-10 확인.
# search.naver.com 은 Referer·Sec-Fetch 헤더가 없으면 403(차단 페이지)을 돌려주고,
# 결과는 fender(sds-comps) 마크업으로만 내려온다. field=1 이 '제목' 검색이라
# [그래픽]이 제목에 붙은 기사만 걸러진다(전체 검색은 GPU·그래픽카드 기사가 대부분).
NAVER_GRAPHIC_SEARCH = ("https://search.naver.com/search.naver?where=news&field=1"
                        "&query=%5B%EA%B7%B8%EB%9E%98%ED%94%BD%5D&sort=1")
NAVER_SEARCH_MORE = "https://s.search.naver.com/p/newssearch/4/api/tab/more"
NAVER_SEARCH_HEADERS = {
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
    "Accept-Language": "ko-KR,ko;q=0.9,en-US;q=0.8,en;q=0.7",
    "Referer": "https://www.naver.com/",
    "sec-ch-ua": '"Not_A Brand";v="8", "Chromium";v="120", "Google Chrome";v="120"',
    "sec-ch-ua-mobile": "?0",
    "sec-ch-ua-platform": '"Windows"',
    "Sec-Fetch-Dest": "document",
    "Sec-Fetch-Mode": "navigate",
    "Sec-Fetch-Site": "same-site",
    "Sec-Fetch-User": "?1",
    "Upgrade-Insecure-Requests": "1",
}
GRAPHIC_SEARCH_PAGES = (1, 11, 21)   # 한 쪽 10건 — 30건이면 오늘 [그래픽]을 덮기에 충분하다
GRAPHIC_SEARCH_CACHE = DATA_DIR / "graphic_search_cache.json"
GRAPHIC_SEARCH_TTL = 10 * 60        # 초 — 새로고침을 연달아 눌러도 네이버를 두드리지 않게
GRAPHIC_TAG = re.compile(r"^\s*\[(?:그래픽|오늘의\s*그래픽|인포그래픽)\]\s*")
IMG_NEWS_ORIGIN = re.compile(
    r"imgnews\.pstatic\.net/image/origin/(\d+)/(\d{4})/(\d{2})/(\d{2})/(\d+)\.(?:jpg|jpeg|png)")


def _graphic_row(title: str, press: str, url: str, published: datetime,
                 image: str, now: datetime, source: str) -> dict:
    age_min = max(0, int((now - published).total_seconds() // 60))
    return {
        "title": _clean(title),
        "press": _clean(press) or "네이버뉴스",
        "url": url,
        "image": image,
        "source": source,
        "published": published.isoformat(timespec="minutes"),
        "published_label": published.strftime("%Y-%m-%d %H:%M"),
        "ago": ago_label(published, now),
        "age_min": age_min,
        "beyond_window": age_min > WINDOW_HOURS * 60,
        "comments": None,
        "_dt": published,
    }


def _yna_graphics(now: datetime) -> list[dict]:
    """연합뉴스 그래픽 목록 — 실제 인포그래픽 이미지 주소까지 바로 준다."""
    page = _get(YNA_GRAPHIC_URL, 4.0, "https://www.yna.co.kr/", 0)
    out: list[dict] = []
    for block in re.findall(r'<li>\s*<div class="item-box01">(.*?)</li>', page, re.S):
        href = re.search(r'href="(https://www\.yna\.co\.kr/view/[^"]+)"', block)
        img = re.search(r'<img\s+src="(https://[^"]+?\.(?:jpg|jpeg|png))"', block)
        title = re.search(r'class="title01">\s*(.*?)\s*</span>', block, re.S)
        when = re.search(r'class="txt-time">\s*(\d{4}-\d{2}-\d{2}[ T]\d{2}:\d{2})', block)
        if not (href and img and title):
            continue
        pub = parse_date_text(when.group(1), now) if when else None
        if pub is None:
            continue
        row = _graphic_row(title.group(1), "연합뉴스", href.group(1), pub,
                           img.group(1), now, "yna")
        # 페이지의 선택 저장 키가 항목마다 달라지도록 기사 고유 id를 넣어 둔다
        row["oid"] = "graphic"
        m_id = re.search(r"/view/([A-Za-z0-9]+)", href.group(1))
        row["aid"] = m_id.group(1) if m_id else re.sub(r"\W", "", img.group(1))[-16:]
        out.append(row)
    return out


def _search_params(start: int) -> dict:
    """네이버 뉴스 검색 '더보기' API 파라미터(검색 페이지가 쓰는 값 그대로)."""
    return {
        "abt": "null", "de": "", "ds": "", "eid": "", "field": 1, "force_original": "",
        "is_dts": 0, "is_sug_officeid": 0, "mynews": 0, "news_office_checked": "",
        "nlu_query": "", "nqx_theme": "", "nso": "so:dd,p:all,a:all", "nx_and_query": "",
        "nx_search_hlquery": "", "nx_search_query": "", "nx_sub_query": "",
        "office_category": "", "office_section_code": 0, "office_type": 0, "pd": -1,
        "photo": 0, "qdt": 0, "query": "[그래픽]", "query_original": "", "rev": 0,
        "service_area": "", "sm": "tab_smr", "sort": 1, "spq": 0, "ssc": "tab.news.all",
        "start": start,
    }


def _naver_search_html(start: int) -> str:
    """뉴스 검색 결과 HTML 조각 — 11건째부터는 '더보기' API 로 받는다."""
    r = _session().get(NAVER_SEARCH_MORE, params=_search_params(start),
                       headers=NAVER_SEARCH_HEADERS, timeout=4.5)
    if r.status_code != 200:
        raise RuntimeError("HTTP %s" % r.status_code)
    try:
        return r.json()["collection"][0]["html"]
    except Exception:
        return r.text


def _naver_search_page() -> str:
    """첫 쪽 검색 결과 페이지 — 더보기 API 가 막혔을 때의 대비책."""
    r = _session().get(NAVER_GRAPHIC_SEARCH, headers=NAVER_SEARCH_HEADERS, timeout=4.5)
    if r.status_code != 200:
        raise RuntimeError("HTTP %s" % r.status_code)
    return r.text


def _naver_search_rows(text: str, now: datetime) -> list[dict]:
    """네이버 뉴스 검색 결과에서 제목이 [그래픽] 인 기사만 뽑는다.

    fender(sds-comps) 마크업은 결과 하나가 '언론사 프로필 → 제목 → 본문·이미지' 순서라
    프로필 제목 표시(sds-comps-profile-info-title-text)를 경계로 잘라야 언론사·시각이
    이웃 기사 것으로 섞이지 않는다.
    """
    rows: list[dict] = []
    for chunk in text.split("sds-comps-profile-info-title-text")[1:]:
        cut = chunk.find("sds-comps-text-type-headline1")
        if cut < 0:
            continue
        head, body = chunk[:cut], chunk[cut:]
        m = re.search(r'sds-comps-text-type-headline1"?\s*>(.*?)</span>', body, re.S)
        if not m:
            continue
        raw_title = _clean(m.group(1)).lstrip("> ").strip()
        if not GRAPHIC_TAG.match(raw_title):
            continue
        title = GRAPHIC_TAG.sub("", raw_title).strip() or raw_title
        pm = re.search(r"<span[^>]*>([^<]{1,24})</span>", head)
        press = _clean(pm.group(1)) if pm else ""
        if press in ("새 창 열림", "더보기"):
            press = ""
        pub = None
        tm = re.search(r">\s*(\d+\s*(?:분|시간|일)\s*전|방금\s*전)\s*<", head)
        if tm:
            pub = parse_date_text(tm.group(1), now)
        if pub is None:
            tm = re.search(r">\s*(\d{4}\.\d{1,2}\.\d{1,2}\.?\s*(?:오전|오후)?\s*\d{1,2}:\d{2})\s*<", head)
            if tm:
                pub = parse_date_text(tm.group(1), now)
        if pub is None:
            continue          # 시각을 못 읽은 기사는 '방금'으로 속이지 않고 뺀다
        # 기사 주소·네이버뉴스 링크·섬네일은 제목 앞(프로필)에 있거나 제목 뒤(이미지)에 있다.
        nav = re.search(r'href="(https://n\.news\.naver\.com/mnews/article/(\d+)/(\d+)\?[^"]*)"',
                        chunk)
        tit = re.findall(r'<a[^>]*href="([^"]+)"[^>]*data-heatmap-target="\.tit"', chunk)
        url = htmlmod.unescape(nav.group(1)) if nav else (
            htmlmod.unescape(tit[-1]) if tit else "")
        if not url:
            continue
        im = re.search(r"search\.pstatic\.net/common/\?src=([^\"&]+)", chunk)
        image = htmlmod.unescape(unquote(im.group(1))) if im else ""
        if not image:
            continue
        origin = IMG_NEWS_ORIGIN.search(image)
        row = _graphic_row(title, press or "네이버뉴스", url, pub, image, now, "naver")
        row["oid"] = nav.group(2) if nav else (origin.group(1) if origin else "graphic")
        row["aid"] = nav.group(3) if nav else (
            origin.group(5) if origin else re.sub(r"\W", "", image)[-16:])
        rows.append(row)
    return rows


def _graphic_search_cache_get(now: datetime) -> list[dict] | None:
    """최근 10분 안에 받아 둔 [그래픽] 검색 결과(없거나 오래되면 None)."""
    try:
        raw = json.loads(GRAPHIC_SEARCH_CACHE.read_text(encoding="utf-8"))
        if time.time() - float(raw.get("ts") or 0) > GRAPHIC_SEARCH_TTL:
            return None
        out: list[dict] = []
        for c in raw.get("rows") or []:
            pub = parse_date_text(c.get("published", ""), now)
            if pub is None:
                continue
            row = _graphic_row(c.get("title", ""), c.get("press", ""), c.get("url", ""),
                               pub, c.get("image", ""), now, "naver")
            row["oid"] = c.get("oid") or "graphic"
            row["aid"] = c.get("aid") or ""
            out.append(row)
        return out
    except Exception:
        return None


def _graphic_search_cache_put(rows: list[dict]) -> None:
    try:
        DATA_DIR.mkdir(parents=True, exist_ok=True)
        payload = {"ts": time.time(), "rows": [
            {"title": r["title"], "press": r["press"], "url": r["url"],
             "oid": r.get("oid", ""), "aid": r.get("aid", ""),
             "image": r["image"], "published": r["published"]} for r in rows]}
        tmp = GRAPHIC_SEARCH_CACHE.with_suffix(".tmp")
        tmp.write_text(json.dumps(payload, ensure_ascii=False), encoding="utf-8")
        tmp.replace(GRAPHIC_SEARCH_CACHE)
    except Exception:
        pass


def _naver_graphics(now: datetime, deadline: float | None = None) -> list[dict]:
    """네이버 뉴스 검색의 [그래픽] — 연합뉴스 말고도 뉴시스·뉴스1·경제지 그래픽이 올라온다."""
    cached = _graphic_search_cache_get(now)
    if cached is not None:
        return cached
    texts: list[str] = []
    ex = ThreadPoolExecutor(max_workers=len(GRAPHIC_SEARCH_PAGES))
    try:
        futs = [ex.submit(_naver_search_html, s) for s in GRAPHIC_SEARCH_PAGES]
        wait = max(0.6, (deadline - time.time()) if deadline else 3.6)
        try:
            for fut in as_completed(futs, timeout=wait):
                try:
                    texts.append(fut.result())
                except Exception:
                    continue
        except TimeoutError:
            pass
    finally:
        ex.shutdown(wait=False, cancel_futures=True)
    if not texts:
        try:
            texts.append(_naver_search_page())
        except Exception:
            return []
    rows: list[dict] = []
    seen: set[str] = set()
    for text in texts:
        for row in _naver_search_rows(text, now):
            key = canonical_url(row["url"]) or normalize_title(row["title"])
            if key in seen:
                continue
            seen.add(key)
            rows.append(row)
    if rows:
        _graphic_search_cache_put(rows)
    return rows


def _yna_og_image(url: str) -> str:
    """연합뉴스 기사에서 원본 그래픽 주소(og:image) — 네이버 썸네일(500px)보다 크다."""
    try:
        page = _get(url, 3.0, "https://www.yna.co.kr/", 0)
    except Exception:
        return ""
    m = re.search(r'property="og:image"\s+content="([^"]+)"', page)
    return htmlmod.unescape(m.group(1)) if m else ""


def _pick_graphics(rows: list[dict], limit: int, rank) -> list[dict]:
    """출처가 한쪽으로 몰리지 않게 연합뉴스·네이버 검색을 번갈아 고른다."""
    if limit <= 0 or not rows:
        return []
    ordered = sorted(rows, key=rank)
    groups: dict[str, list[dict]] = {}
    for r in ordered:
        groups.setdefault(r.get("source", "yna"), []).append(r)
    picked: list[dict] = []
    used: set[int] = set()
    for r in ordered:                    # FOMC·미국경제 그래픽은 가장 위로
        if len(picked) >= min(4, limit):
            break
        if is_fomc_us_macro(r["title"]):
            picked.append(r)
            used.add(id(r))
    queues = [list(g) for g in groups.values()]
    while len(picked) < limit:
        moved = False
        for q in queues:
            while q and id(q[0]) in used:
                q.pop(0)
            if not q or len(picked) >= limit:
                continue
            r = q.pop(0)
            picked.append(r)
            used.add(id(r))
            moved = True
        if not moved:
            break
    return picked


def _graphic_candidates(now: datetime, deadline: float) -> list[dict]:
    """그래픽 데일리 후보 — 연합뉴스 그래픽 목록 + 네이버 뉴스 검색 [그래픽].

    2026-12-10 이전에는 네이버 검색이 403 으로 막혀 연합뉴스 목록만으로 채워졌다.
    지금은 둘을 합치고, 연합뉴스 목록에 없는 연합뉴스 그래픽은 원본(og:image)으로 해상도를 올린다.
    """
    yna_rows: list[dict] = []
    naver_rows: list[dict] = []
    ex = ThreadPoolExecutor(max_workers=4)
    try:
        f_yna = ex.submit(_yna_graphics, now)
        f_naver = ex.submit(_naver_graphics, now, deadline)
        try:
            yna_rows = f_yna.result(timeout=max(0.4, deadline - time.time()))
        except Exception:
            yna_rows = []
        try:
            naver_rows = f_naver.result(timeout=max(0.2, deadline - time.time())) or []
        except Exception:
            naver_rows = []
        # 연합뉴스 목록에 없는 연합뉴스 [그래픽]만 기사에서 원본 주소를 받아 온다(최대 6건).
        yna_sigs = [_title_sig(r["title"]) for r in yna_rows]
        need = []
        for r in naver_rows:
            if "yna.co.kr/view/" not in r["url"]:
                continue
            sig = _title_sig(r["title"])
            if any(_titles_same_topic(sig, s) for s in yna_sigs):
                continue
            need.append(r)
        if need:
            futs = {ex.submit(_yna_og_image, r["url"]): r for r in need[:6]}
            try:
                for fut in as_completed(futs, timeout=max(0.3, deadline - time.time())):
                    try:
                        big = fut.result()
                    except Exception:
                        continue
                    if big:
                        futs[fut]["image"] = big
            except TimeoutError:
                pass
    finally:
        ex.shutdown(wait=False, cancel_futures=True)

    # 연합뉴스 목록을 먼저 넣어, 같은 그래픽이면 연합뉴스 쪽(원본 _P1)을 남긴다.
    # 같은 그래픽이 (종합)·꼬리표만 달리해 두 번 오거나, 같은 이미지가 두 번 오는 것도 막는다.
    gindex = DedupeIndex()
    kept: list[dict] = []
    for r in yna_rows + naver_rows:
        if r["age_min"] > EXTENDED_HOURS * 60 or not r.get("image"):
            continue
        if is_political_article(r["title"]):      # 정치·분란 그래픽은 싣지 않는다
            continue
        if not is_economic_graphic(r["title"]):   # 비경제(사회·연예·의료정책 등) 그래픽도 거른다
            continue
        if not _image_host_ok(urlsplit(r["image"]).hostname or ""):
            continue
        if gindex.duplicate(r):
            continue
        gindex.add(r)
        kept.append(r)

    # 같은 사건의 그래픽(정년연장 2건, 비대면진료 3건 등)은 가장 최근 1건만 남긴다.
    if len(kept) > 1:
        gclusters = TopicClusters()
        for r in kept:
            gclusters.add(r)
        keep_idx = set(gclusters.representatives().values())
        kept = [r for i, r in enumerate(kept) if i in keep_idx]

    def _rank(r: dict) -> tuple:
        hit = 0 if any(w in r["title"] for w in ECON_WORDS) else 1
        today = 0 if r["_dt"].date() == now.date() else 1
        return (0 if is_fomc_us_macro(r["title"]) else 1, today, hit,
                -r["_dt"].timestamp())

    fresh = [r for r in kept if r["age_min"] <= WINDOW_HOURS * 60]
    older = [r for r in kept if r["age_min"] > WINDOW_HOURS * 60]
    picked = _pick_graphics(fresh, GRAPHIC_LIMIT, _rank)
    if len(picked) < GRAPHIC_MIN:
        picked += _pick_graphics(older, GRAPHIC_LIMIT - len(picked), _rank)
    return [{"title": r["title"], "press": r["press"], "url": r["url"],
             "oid": r.get("oid") or "graphic", "aid": r.get("aid") or "",
             "image": r["image"], "source": r["source"],
             "published": r["published"], "published_label": r["published_label"],
             "ago": r["ago"], "age_min": r["age_min"],
             "beyond_window": r["beyond_window"], "comments": None, "subs": [],
             "fomc": is_fomc_us_macro(r["title"]), "lede": ""} for r in picked]


def comment_count(oid: str, aid: str) -> int | None:
    url = ("https://apis.naver.com/commentBox/cbox/web_neo_list_jsonp.json?ticket=news"
           "&pool=cbox5&lang=ko&country=KR&objectId=news%s,%s&pageSize=1&indexSize=1&page=1"
           % (oid, aid))
    try:
        txt = _get(url, timeout=5, referer="https://n.news.naver.com/", retries=0)
    except Exception:
        return None
    m = re.search(r"\"totalRows\":\s*(\d+)", txt)
    return int(m.group(1)) if m else None


# ---------------------------------------------------------------- 헤드라인 소제목

_BAD_LINE = re.compile(r"^(▶|☞|※|\*|◆|▲|사진\s*=|자료\s*=|그래픽\s*=|영상\s*=|Copyrights|무단\s*전재|"
                       r"재배포|ⓒ|\(끝\)|관련기사|이\s*기사는|구독|로그인|class=|id=)")
_NOISE = ("저작권자", "무단 전재", "AI 학습", "재배포 금지", "카카오톡", "기사제보",
          "제보가 뉴스", "제보를 기다", "구독하기", "홈페이지 =", "http", "=\"", "기자 =",
          "이메일", "카카오톡 제보", "이 기사를", "무단전재")


def _split_sentences(text: str) -> list[str]:
    text = _clean(text)
    if not text:
        return []
    parts = re.split(r"(?<=[.!?])\s+|(?<=다\.)\s+|(?<=다)\s{2,}|(?<=요\.)\s+", text)
    out = []
    for p in parts:
        p = p.strip(" \"'“”‘’")
        if len(p) < 10:
            continue
        if any(n in p for n in _NOISE):
            continue
        if _bad_contact(p):
            continue
        if _BAD_LINE.match(p):
            continue
        out.append(p)
    return out


def _trim(line: str, limit: int = 62) -> str:
    if len(line) <= limit:
        return line
    cut = line[:limit]
    sp = cut.rfind(" ")
    if sp > limit * 0.55:
        cut = cut[:sp]
    return cut.rstrip(" ,·…") + "…"


_CONTACT = re.compile(r"@|^\[?(?:전화|메일|팩스|연락처|사진|제보)\]?|\d{2,4}-\d{3,4}-\d{4}")


def _bad_contact(s: str) -> bool:
    return bool(_CONTACT.search(s))


_CAPTION_TAIL = re.compile(r"^\d{1,2}일\s.*(?:열린|방문한|촬영|만난|모습|현장|간담회|기념)")


def _bad_caption(s: str) -> bool:
    t = s.strip()
    if t.startswith("[") and "]" not in t:      # 잘린 사진 설명
        return True
    if t.endswith(".") and not re.search(r"(다|요|음|함|죠|까|네|지)[.\"'’”]?$", t):
        return True                            # "서울 ○○ 본사." 처럼 서술어가 없는 사진 설명
    if _CAPTION_TAIL.match(t):
        return True
    return any(x in t for x in ("사진", "제공", "왼쪽부터", "ⓒ", "자료사진", "촬영", "브리핑을 하고")) \
        or t.endswith(("로고", "포스터", "이미지", "캡처")) \
        or bool(re.search(r"기자$", t))


def _short_pieces(sentence: str, limit: int = 46) -> list[str]:
    """긴 문장을 마디 단위로 1~2줄로 나눈다."""
    s = sentence.strip()
    if len(s) <= limit * 1.5:
        return [_trim(s, limit)]
    for sep in (", ", "…", "·", " / "):
        idx = s.find(sep, 12)
        if 12 < idx <= limit + 8:
            head = s[:idx].rstrip(" ,")
            tail = s[idx + len(sep):].strip()
            if len(head) >= 10:
                return [_trim(head, limit)] + ([_trim(tail, limit)] if len(tail) >= 10 else [])
    return [_trim(s, limit)]


def _strip_boiler(s: str) -> str:
    s = re.sub(r"^\s*\[[^\]]{1,14}\]\s*", "", s)
    s = re.sub(r"^\s*[가-힣]{2,6}\s*\[[^\]]{1,14}\]\s*", "", s)
    s = re.sub(r"^\s*[=•·]\s*", "", s)
    s = re.sub(r"\s*(?:뉴시스|연합뉴스|뉴스1)\s*$", "", s)
    return s.strip()


def article_details(oid: str, aid: str, fallback: str = "", title: str = "",
                    now: datetime | None = None) -> tuple[list[str], datetime | None]:
    """기사 본문에서 깔끔한 소제목 2~4줄과 발행시각을 뽑는다."""
    now = now or datetime.now(KST)
    sentences: list[str] = []   # 요약 문장 후보
    heads: list[str] = []       # 기사가 직접 단 짧은 소제목 후보
    published: datetime | None = None
    try:
        page = _get(article_url(oid, aid), timeout=3.5, retries=0,
                    referer="https://news.naver.com/section/101")
    except Exception:
        page = ""

    if page:
        stamp = re.search(r'data-date-time="(\d{4}-\d{2}-\d{2} \d{2}:\d{2}:\d{2})"', page)
        if not stamp:
            stamp = re.search(r'article:published_time"\s+content="(\d{4}-\d{2}-\d{2}[T ]\d{2}:\d{2})', page)
        if not stamp:
            stamp = re.search(r'media_end_head_info_datestamp_time[^>]*>\s*([0-9][^<]{8,30})<', page)
        if stamp:
            published = parse_date_text(stamp.group(1), now)
        summary = re.search(r'class="media_end_head_autosummary"[^>]*>(.*?)</div>', page, re.S)
        if summary:
            sentences.extend(_split_sentences(summary.group(1)))
        body_m = re.search(r'<article[^>]*id="dic_area"[^>]*>(.*?)</article>', page, re.S)
        body = body_m.group(1) if body_m else ""
        if body:
            segs = [_clean(x) for x in re.split(r"<br[^>]*>|\n", body)]
            segs = [s for s in segs if s]
            for seg in segs[:10]:
                if 8 <= len(seg) <= 28 and not re.search(r"[.!?…]$", seg) \
                        and "[" not in seg and "]" not in seg \
                        and not _bad_caption(seg) and not _BAD_LINE.match(seg) \
                        and not any(n in seg for n in _NOISE):
                    heads.append(_strip_boiler(seg))
            if not sentences:
                for seg in segs[:6]:
                    sentences.extend(_split_sentences(seg))

    if fallback and len(sentences) < 2:
        sentences = _split_sentences(fallback) + sentences

    lines: list[str] = []
    if len(heads) >= 2:
        lines = [_trim(h, 28) for h in heads[:4]]
    else:
        for s in sentences:
            lines.extend(_short_pieces(s, 40))
            if len(lines) >= 3:
                break
        if len(lines) < 2 and heads:
            lines = [_trim(h, 28) for h in heads[:2]] + lines

    lines = [l for l in lines if '="' not in l and not _bad_caption(l) and not _bad_contact(l)][:6]

    out: list[str] = []
    seen = {re.sub(r"\W", "", title)}
    prefixes: set[str] = set()
    for line in lines:
        line = _trim(_strip_boiler(line))
        key = re.sub(r"\W", "", line)
        if not key or key in seen or key[:14] in prefixes:
            continue
        seen.add(key)
        prefixes.add(key[:14])
        out.append(line)
        if len(out) >= 4:
            break

    if len(out) < 2:                       # 한 줄뿐이면 요약문(lede)·본문 문장으로 채운다
        for extra in _split_sentences(fallback) + sentences:
            extra = _trim(_strip_boiler(extra))
            key = re.sub(r"\W", "", extra)
            if not key or key in seen or key[:14] in prefixes or _bad_caption(extra) or _bad_contact(extra):
                continue
            seen.add(key)
            prefixes.add(key[:14])
            out.append(extra)
            if len(out) >= 2:
                break
    return out[:4], published


# ---------------------------------------------------------------- 수집 파이프라인

def _sample(items: list[dict], newest: int, mod: int) -> list[dict]:
    """새 기사는 모두, 나머지는 기사 id 해시로 고정 표본을 뽑는다.
    표본이 실행마다 흔들리지 않아 새로고침해도 결과가 안정적이고 댓글 수 캐시도 따뜻하게 유지된다."""
    out = list(items[:newest])
    seen = {(i["oid"], i["aid"]) for i in out}
    for it in items[newest:]:
        key = (it["oid"], it["aid"])
        if key in seen:
            continue
        if zlib.crc32((it["oid"] + it["aid"]).encode()) % mod == 0:
            out.append(it)
            seen.add(key)
    return out


def _spread(items: list[dict], n: int) -> list[dict]:
    if n <= 0 or not items:
        return []
    if len(items) <= n:
        return list(items)
    step = len(items) / float(n)
    picked, seen = [], set()
    for k in range(n):
        it = items[min(len(items) - 1, int(round(k * step)))]
        key = (it["oid"], it["aid"])
        if key in seen:
            continue
        seen.add(key)
        picked.append(it)
    return picked


def _list_jobs(now: datetime) -> list[tuple[str, str]]:
    """(section_key, url) 목록. 12시간 창을 채우도록 오늘·어제 날짜 목록을 깊게 내려간다.

    날짜별 목록은 하루치만 주므로 "오늘 목록의 끝"이 "어제 목록의 시작"과 이어진다.
    시간당 약 1페이지(50건)씩 쌓이니, 오늘은 시간대만큼, 어제는 26시간 창을 덮을 만큼 내려간다.
    """
    jobs: list[tuple[str, str]] = []
    today = now.strftime("%Y%m%d")
    yesterday = (now - timedelta(days=1)).strftime("%Y%m%d")
    hours_today = now.hour + now.minute / 60.0
    pages_today = max(2, min(24, int(hours_today) + 2))
    pages_yesterday = max(3, min(34, int(EXTENDED_HOURS - hours_today) + 4))
    per_section: dict[str, list[str]] = {}
    for key, _label, sid2 in SECTIONS:
        urls = ["https://news.naver.com/main/list.naver?mode=LS2D&mid=sec"
                "&sid1=101&sid2=%s&listType=title&date=%s&page=%d"
                % (sid2, yesterday, p) for p in range(1, pages_yesterday + 1)]
        urls += ["https://news.naver.com/main/list.naver?mode=LS2D&mid=sec"
                 "&sid1=101&sid2=%s&listType=title&date=%s&page=%d"
                 % (sid2, today, p) for p in range(1, pages_today + 1)]
        per_section[key] = urls
    # 섹션을 번갈아 제출해 마감에 걸려도 모든 섹션이 최신 페이지를 먼저 갖게 한다
    longest = max(len(v) for v in per_section.values())
    for i in range(longest):
        for key, _label, _sid in SECTIONS:
            if i < len(per_section[key]):
                jobs.append((key, per_section[key][i]))
    return jobs


def _decorate(item: dict, now: datetime, section: str) -> dict:
    published = parse_date_text(item.get("when", ""), now)
    if published is None:
        published = now
    item["published"] = published.isoformat(timespec="minutes")
    item["age_min"] = max(0, int((now - published).total_seconds() // 60))
    item["ago"] = ago_label(published, now)
    item["url"] = article_url(item["oid"], item["aid"])
    item["sec"] = section
    item["_dt"] = published
    item["comments"] = None
    item["fomc"] = is_fomc_us_macro(item.get("title", ""), item.get("lede", ""))
    item["political"] = is_political_article(item.get("title", ""), item.get("lede", ""))
    return item


def collect(budget_s: float = 8.4) -> dict:
    t0 = time.time()
    now = datetime.now(KST)
    deadline = t0 + budget_s
    # 목록·헤드라인·그래픽 피드는 한 풀에서 병렬로 당기고, 이 시각까지만 기다린다.
    # 남은 시간은 전부 댓글 수 조회에 쓴다(섹션이 다섯이라 이 배분이 중요하다).
    list_deadline = t0 + max(1.6, budget_s * 0.28)

    # 1) 목록 페이지 병렬 수집 ---------------------------------------------
    jobs = _list_jobs(now)
    results: dict[str, list[str]] = {}
    ex = ThreadPoolExecutor(max_workers=LIST_WORKERS)
    head_page = ""
    graphic_items: list[dict] = []
    gpool = ThreadPoolExecutor(max_workers=3)
    try:
        graph_fut = gpool.submit(_graphic_candidates, now, t0 + budget_s * 0.55)
        # 헤드라인은 경제 섹션 홈에서 따로 받는다.
        # 32개 일꾼은 먼저 넣은 일부터 집어 가므로, 목록 100여 건보다 **먼저** 넣어야
        # 새벽처럼 응답이 느릴 때도 헤드라인을 놓치지 않는다(예전엔 마지막에 넣어 0건이 났다).
        head_fut = ex.submit(_get, "https://news.naver.com/section/101", 4.0,
                             "https://news.naver.com/", 0)
        futs = {
            ex.submit(_get, url, 3.5, "https://news.naver.com/section/101", 0): key
            for key, url in jobs
        }
        try:
            for fut in as_completed(futs, timeout=max(0.4, list_deadline - time.time())):
                try:
                    results.setdefault(futs[fut], []).append(fut.result())
                except Exception:
                    continue
        except TimeoutError:
            pass
        # 헤드라인은 5건을 반드시 채워야 하므로 조금 더 기다린다(댓글 조회 몫은 남겨 둔다).
        try:
            head_page = head_fut.result(timeout=max(0.6, min(2.2, deadline - 3.0 - time.time())))
        except Exception:
            head_page = ""
    finally:
        ex.shutdown(wait=False, cancel_futures=True)

    # 첫 시도가 비었으면 한 번만 다시 받아 본다(남은 시간이 있을 때만)
    if not headline_candidates(head_page) and deadline - time.time() > 3.2:
        try:
            head_page = _get("https://news.naver.com/section/101", 3.0,
                             "https://news.naver.com/", 0)
        except Exception:
            head_page = ""

    # 2) 후보 정리 ---------------------------------------------------------
    # 목록 HTML에는 다른 섹션 기사가 섞여 들어오는 경우가 있다(배너·추천 블록).
    # 네이버가 기사에 붙인 section2_id 가 요청한 섹션과 다른 기사는 버린다.
    pools: dict[str, list[dict]] = {}
    for key, _label, sid in SECTIONS:
        seen: dict[tuple, dict] = {}
        for page in results.get(key, []):
            parsed = parse_new_list(page)
            if not parsed:
                parsed = parse_old_list(page)
            for it in parsed:
                k = (it["oid"], it["aid"])
                if k in seen:
                    if not seen[k].get("lede") and it.get("lede"):
                        seen[k]["lede"] = it["lede"]
                    continue
                if it.get("sec2") and it["sec2"] != sid:
                    continue
                seen[k] = _decorate(dict(it), now, key)
        pool = [v for v in seen.values()
                if 0 <= (now - v["_dt"]).total_seconds() <= EXTENDED_HOURS * 3600
                and not v.get("political")]
        pool.sort(key=lambda x: x["_dt"], reverse=True)
        pools[key] = pool

    # 3) 댓글 수 조회 표본 (12시간 창에 고르게 + 하루치 보충) -------------------
    scan: list[dict] = []
    per_key: dict[str, list[dict]] = {}
    for key in pools:
        fresh = [i for i in pools[key] if (now - i["_dt"]).total_seconds() <= WINDOW_HOURS * 3600]
        older = [i for i in pools[key] if (now - i["_dt"]).total_seconds() > WINDOW_HOURS * 3600]
        # 최신 100건은 전부 보고, 나머지는 12시간 창 전체에 고르게 퍼뜨린다.
        # 목록을 깊게 내려가므로 '가운데 시간대'의 댓글 많은 기사를 놓치지 않게 하는 게 핵심이다.
        older_n = min(len(older), int(SCAN_PER_SECTION * OLDER_SCAN_RATIO))
        fresh_n = max(0, SCAN_PER_SECTION - older_n)
        head_part = fresh[:100]
        rest = _spread(fresh[100:], max(0, fresh_n - len(head_part)))
        tail = _spread(older, older_n)
        per_key[key] = (head_part + rest + tail)[:SCAN_PER_SECTION]
    # 섹션을 번갈아 넣어 마감에 걸리면서도 한 섹션이 굶지 않게 한다
    longest = max([len(v) for v in per_key.values()] or [0])
    for i in range(longest):
        for key in per_key:
            if i < len(per_key[key]):
                scan.append(per_key[key][i])

    # 4) 헤드라인 5개 (소제목 포함) — 댓글 수 조회와 나란히 -------------------
    # 헤드라인은 네이버 경제 섹션(101)의 헤드라인 블록만 쓴다.
    # 목록 기사로 채우지 않는다 — 목록 기사가 섞이면 '헤드라인'이 아니게 된다.
    heads = [h for h in headline_candidates(head_page)
             if not is_political_article(h["title"], h.get("lede", ""))]
    headline_items: list[dict] = []
    hpool = ThreadPoolExecutor(max_workers=5)
    subs_futs: dict = {}
    if heads:
        try:
            subs_futs = {
                hpool.submit(article_details, h["oid"], h["aid"], h.get("lede", ""),
                             h["title"], now): h
                for h in heads
            }
        except Exception:
            subs_futs = {}
        for i, h in enumerate(heads):
            item = _decorate(dict(h), now, "headline")
            if not item.get("subs"):
                item["subs"] = [_trim(s) for s in _split_sentences(h.get("lede", ""))[:3]]
            item["subs"] = item["subs"][:4]
            headline_items.append(item)

    # 5) 댓글 수 병렬 조회 (마감 시각까지) — 헤드라인을 먼저 넣어 굵지 않게 ----
    targets = headline_items + scan
    known = _load_cmt_cache()
    now_ts = time.time()
    todo: list[dict] = []
    for it in targets:
        hit = known.get(it["oid"] + "/" + it["aid"])
        if hit and now_ts - hit[1] < CM_CACHE_TTL:
            it["comments"] = int(hit[0])
        else:
            todo.append(it)
    if todo:
        ex = ThreadPoolExecutor(max_workers=COMMENT_WORKERS)
        fut_map = {ex.submit(comment_count, it["oid"], it["aid"]): it for it in todo}
        try:
            for fut in as_completed(fut_map, timeout=max(0.8, deadline - 2.0 - time.time())):
                try:
                    cnt = fut.result()
                except Exception:
                    continue
                if cnt is None:
                    continue
                fut_map[fut]["comments"] = cnt
                known[fut_map[fut]["oid"] + "/" + fut_map[fut]["aid"]] = (cnt, now_ts)
        except TimeoutError:
            pass
        finally:
            ex.shutdown(wait=False, cancel_futures=True)
        _save_cmt_cache(known)

    # 5-1) 헤드라인 소제목 채우기(댓글 조회와 겹쳐 돌린 결과 받기) ----------
    # 기사 페이지 응답이 느린 시간대가 있어, 댓글 조회가 끝난 뒤 2초를 남겨 두고 받는다.
    if subs_futs:
        try:
            for fut in as_completed(subs_futs, timeout=max(0.2, deadline - 0.1 - time.time())):
                h = subs_futs[fut]
                try:
                    subs, pub = fut.result()
                except Exception:
                    continue
                if subs:
                    h["subs"] = subs
                if pub:
                    h["_pub"] = pub
        except TimeoutError:
            pass
        finally:
            hpool.shutdown(wait=False, cancel_futures=True)
        for item in headline_items:
            src = next((h for h in heads if h["oid"] == item["oid"] and h["aid"] == item["aid"]), None)
            if not src:
                continue
            if src.get("subs"):
                item["subs"] = src["subs"][:4]
                if not item.get("subs"):
                    item["subs"] = [_trim(s) for s in _split_sentences(src.get("lede", ""))[:3]]
            if src.get("_pub"):
                item["_dt"] = src["_pub"]
                item["published"] = src["_pub"].isoformat(timespec="minutes")
                item["age_min"] = max(0, int((now - src["_pub"]).total_seconds() // 60))
                item["ago"] = ago_label(src["_pub"], now)
            else:
                # 발행 시각을 못 읽었으면 '방금 전'으로 거짓 표시하지 않는다
                item["published"] = ""
                item["ago"] = ""
                item["age_min"] = 0

    # 5-2) 그래픽 데일리 결과 받기 -----------------------------------------
    try:
        graphic_items = graph_fut.result(timeout=max(0.2, deadline - 0.1 - time.time()))
    except Exception:
        graphic_items = []
    finally:
        gpool.shutdown(wait=False, cancel_futures=True)

    # 6) 선별 --------------------------------------------------------------
    sections: dict[str, dict] = {}
    # 헤드라인·전 섹션 후보를 같은 사건(토픽)으로 묶는다. 같은 사건이면
    # 대표 1건(최다 댓글 → 최신 기사)만 남기고 나머지는 어느 섹션에도 싣지 않는다.
    def make_rank_key(promote: set):
        def rank_key(x: dict) -> tuple:
            """FOMC·미국경제 1순위 → 댓글 10+ → 12시간 안쪽 → 댓글 많은 순 → 최신순."""
            cmt = x.get("comments") or 0
            return (0 if (x["oid"], x["aid"]) in promote else 1,
                    0 if cmt >= MIN_COMMENTS else 1,
                    0 if x["age_min"] <= WINDOW_HOURS * 60 else 1,
                    -cmt,
                    -x["_dt"].timestamp())
        return rank_key

    section_state: dict[str, dict] = {}
    for key, label, _sid in SECTIONS:
        pool_all = [i for i in pools[key] if i.get("comments") is not None]
        # FOMC·미국경제는 섹션 맨 위로 올리되, 같은 이야기 재탕이 섹션을 다 채우지 않게
        # 댓글이 붙은 것(FOMC_CAP건)까지만 우선한다. 나머지는 댓글 인기순에 섞는다.
        fomc_items = sorted((i for i in pool_all if i.get("fomc")),
                            key=lambda x: (-(x.get("comments") or 0), -x["_dt"].timestamp()))
        promote = set([(i["oid"], i["aid"]) for i in fomc_items
                       if (i.get("comments") or 0) >= FOMC_MIN_COMMENTS][:FOMC_CAP])
        if not promote:
            # 댓글이 아직 없는 급보만 예외로 맨 위에 올린다(1시간 30분 안에 나온 FOMC 기사).
            promote = {(i["oid"], i["aid"]) for i in fomc_items
                       if i["age_min"] <= 90} or set()
        rk = make_rank_key(promote)
        pool_all.sort(key=rk)
        section_state[key] = {"label": label, "pool": pool_all, "rank_key": rk}

    # 토픽 묶음은 헤드라인 + 섹션별 상위 후보까지만 비교한다 — 실릴 만한 기사는
    # 모두 이 안에 있고, 수천 건 전수 비교를 피한다.
    TOPIC_CANDIDATE_DEPTH = 42
    clusters = TopicClusters()
    node_ids: dict[int, int] = {}

    def _add_candidate(it: dict) -> None:
        if id(it) in node_ids:
            return
        node_ids[id(it)] = clusters.add(it)

    for it in headline_items:
        _add_candidate(it)
    for key, _label, _sid in SECTIONS:
        for it in section_state[key]["pool"][:TOPIC_CANDIDATE_DEPTH]:
            _add_candidate(it)

    rep_idx = clusters.representatives()
    rep_ids = {id(clusters.items[i]) for i in rep_idx.values()}
    rep_keys = {(str(clusters.items[i].get("oid") or ""), str(clusters.items[i].get("aid") or ""))
                for i in rep_idx.values()}

    def _root_of(it: dict) -> int | None:
        node = node_ids.get(id(it))
        return clusters.find(node) if node is not None else None

    def _is_rep(it: dict) -> bool:
        if id(it) in node_ids:
            key = (str(it.get("oid") or ""), str(it.get("aid") or ""))
            return id(it) in rep_ids or key in rep_keys
        return True

    index = DedupeIndex()
    used_roots: set[int] = set()
    unique_heads: list[dict] = []
    for item in sorted(headline_items, key=lambda x: 0 if x.get("fomc") else 1):
        root = _root_of(item)
        if root is not None and (not _is_rep(item) or root in used_roots):
            continue
        if index.duplicate(item):
            continue
        index.add(item)
        unique_heads.append(item)
        if root is not None:
            used_roots.add(root)
    headline_items = unique_heads

    for key, label, _sid in SECTIONS:
        st = section_state[key]
        pool = st["pool"]
        rk = st["rank_key"]
        # 자르기 전에 중복을 걸러 낸다 — 그래야 중복 하나 때문에 섹션이 11건으로 줄지 않고,
        # 뒤에 있는 다른 기사가 그 자리를 채운다.
        # 댓글 10+ 가 모자라면 댓글 적은 기사로 채워서 빈 섹션을 만들지 않는다.
        picked: list[dict] = []
        for it in pool:
            if len(picked) >= PER_SECTION_LIMIT:
                break
            root = _root_of(it)
            if root is not None and (not _is_rep(it) or root in used_roots):
                continue
            if index.duplicate(it):
                continue
            index.add(it)
            picked.append(it)
            if root is not None:
                used_roots.add(root)
        picked.sort(key=rk)
        extended = any(i["age_min"] > WINDOW_HOURS * 60 for i in picked)
        plus = len([i for i in picked if (i.get("comments") or 0) >= MIN_COMMENTS])
        sections[key] = {
            "key": key,
            "label": label,
            "items": [_public(i) for i in picked],
            "scanned": len([i for i in pools[key] if i.get("comments") is not None]),
            "plus": plus,
            "extended": extended,
            "note": "" if picked else "지금은 실을 만한 기사가 없습니다.",
        }

    # 그래픽은 기사와 다른 자산이지만, 기사 제목과 똑같은 그래픽과
    # 정치·안보·비경제 그래픽은 걸러 낸다.
    news_titles = {nt for nt, _tk in index.titles}
    graphic_items = [g for g in graphic_items
                     if normalize_title(g.get("title", "")) not in news_titles
                     and not is_political_article(g.get("title", ""))
                     and is_economic_graphic(g.get("title", ""))]

    sections_out = {"headline": {
        "key": "headline",
        "label": "헤드라인",
        "items": [_public(i) for i in headline_items],
        "extended": False,
        "note": "" if headline_items else "헤드라인을 불러오지 못했습니다.",
    }}
    sections_out.update(sections)
    sections_out["graphic"] = {
        "key": "graphic",
        "label": "그래픽 데일리",
        "items": graphic_items,
        "extended": any(i.get("beyond_window") for i in graphic_items),
        "note": "" if graphic_items else "지금은 새 [그래픽] 기사가 없습니다.",
    }

    date_label = "%d년 %d월 %d일 %s" % (now.year, now.month, now.day, WEEKDAYS[now.weekday()])
    data = {
        "ok": True,
        "date": now.strftime("%Y-%m-%d"),
        "date_label": date_label,
        "weekday": WEEKDAYS[now.weekday()],
        "title": "[5분 경제] %s 경제뉴스" % date_label,
        "fetched_at": now.strftime("%Y-%m-%dT%H:%M"),
        "fetched_label": "%d월 %d일 %02d:%02d 기준" % (now.month, now.day, now.hour, now.minute),
        "notice": NOTICE,
        "hashtags": HASHTAGS,
        "min_comments": MIN_COMMENTS,
        "window_hours": WINDOW_HOURS,
        "priority_label": "FOMC·미국경제 1순위",
        "sections": sections_out,
        "counts": {k: len(v["items"]) for k, v in sections_out.items()},
        "took_ms": int((time.time() - t0) * 1000),
    }
    return data


def _public(item: dict) -> dict:
    return {
        "oid": item["oid"],
        "aid": item["aid"],
        "title": item["title"],
        "url": item["url"],
        "press": item.get("press", ""),
        "published": item.get("published", ""),
        "ago": item.get("ago", ""),
        "age_min": item.get("age_min", 0),
        "comments": item.get("comments"),
        "subs": item.get("subs", []),
        "fomc": bool(item.get("fomc")),
        "lede": _trim(item.get("lede", ""), 110),
        "beyond_window": item.get("age_min", 0) > WINDOW_HOURS * 60,
    }


# ---------------------------------------------------------------- 캐시

CMT_CACHE_FILE = DATA_DIR / "comment_cache.json"


def _load_cmt_cache() -> dict:
    """최근 조회한 댓글 수 캐시 {oid/aid: [count, epoch]}."""
    try:
        raw = json.loads(CMT_CACHE_FILE.read_text(encoding="utf-8"))
        if not isinstance(raw, dict):
            return {}
        cutoff = time.time() - 6 * 3600
        return {k: v for k, v in raw.items()
                if isinstance(v, list) and len(v) == 2 and v[1] > cutoff}
    except Exception:
        return {}


def _save_cmt_cache(data: dict) -> None:
    try:
        if len(data) > 4000:
            items = sorted(data.items(), key=lambda kv: kv[1][1], reverse=True)[:4000]
            data = dict(items)
        DATA_DIR.mkdir(parents=True, exist_ok=True)
        tmp = CMT_CACHE_FILE.with_suffix(".tmp")
        tmp.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
        tmp.replace(CMT_CACHE_FILE)
    except Exception:
        pass


def _read_cache() -> dict | None:
    try:
        return json.loads(BRIEF_FILE.read_text(encoding="utf-8"))
    except Exception:
        return None


def _write_cache(data: dict) -> None:
    try:
        DATA_DIR.mkdir(parents=True, exist_ok=True)
        tmp = BRIEF_FILE.with_suffix(".tmp")
        tmp.write_text(json.dumps(data, ensure_ascii=False, indent=1), encoding="utf-8")
        tmp.replace(BRIEF_FILE)
    except Exception:
        pass


def _fresh(data: dict | None, now: datetime) -> bool:
    if not data or not data.get("ok"):
        return False
    if data.get("date") != now.strftime("%Y-%m-%d"):
        return False
    try:
        fetched = datetime.strptime(data.get("fetched_at", ""), "%Y-%m-%dT%H:%M").replace(tzinfo=KST)
    except Exception:
        return False
    return timedelta(0) <= (now - fetched) < timedelta(hours=CACHE_HOURS)


# ---------------------------------------------------------------- 메일 보내기 초안
# 페이지는 외부로 메일을 직접 보낼 수 없고, 백엔드도 '보내는' 일은 하지 않는다.
# 그래서 [메일 보내기]를 누를 때 페이지가 '무엇을 골랐는지'(섹션·기사·수정한 소제목)를
# POST api/email-draft 로 남기고, 곧이어 prompt: 링크로 대화에 요청이 들어오면
# 도우미가 GET api/email-draft 로 같은 초안을 받아 그대로 메일로 보낸다.
# 제목·본문 HTML·텍스트는 백엔드가 만들기 때문에, 지금 브리핑과 화면 선택이 언제나 맞는다.

EMAIL_DRAFT_FILE = DATA_DIR / "latest_email_draft.json"
EMAIL_DRAFT_TTL = 6 * 3600          # 저장한 선택을 쓸 수 있는 시간(초)
EMAIL_RECIPIENT = "tjdghqkd@naver.com"
EMAIL_SECTION_ORDER = [("headline", "헤드라인"), ("economy", "경제"), ("finance", "금융"),
                       ("stock", "증권"), ("global", "글로벌 경제"),
                       ("realestate", "부동산"), ("graphic", "그래픽 데일리")]
GRAPHIC_GUIDE = "※ 위 그래픽 이미지는 원본 주소에서 내려받아 본문에 올려 주세요."
EMAIL_SEND_NOTE = (
    "본문 HTML의 그래픽 이미지는 절대 주소(원본)입니다. 메일에 이미지를 첨부하려면 "
    "graphics[].image 를 내려받아 graphics[].filename 으로 붙이고, HTML에서 그 항목의 "
    "<img src> 를 cid:<filename> 으로 바꾸면 됩니다. 첨부 없이 보내도 수신 메일에서 "
    "이미지가 보입니다(수신 측이 원격 이미지를 막은 경우에만 자리표시).")


def _esc(v) -> str:
    return htmlmod.escape(str(v if v is not None else ""), quote=True)


def _now_iso() -> str:
    return datetime.now(KST).isoformat(timespec="seconds")


def _read_email_draft() -> dict | None:
    try:
        raw = json.loads(EMAIL_DRAFT_FILE.read_text(encoding="utf-8"))
        return raw if isinstance(raw, dict) else None
    except Exception:
        return None


def _write_email_draft(payload: dict) -> bool:
    try:
        DATA_DIR.mkdir(parents=True, exist_ok=True)
        tmp = EMAIL_DRAFT_FILE.with_suffix(".tmp")
        tmp.write_text(json.dumps(payload, ensure_ascii=False), encoding="utf-8")
        tmp.replace(EMAIL_DRAFT_FILE)
        return True
    except Exception:
        return False


def _state_values() -> dict:
    """페이지가 저장한 값(localStorage)의 사본 — STATE_FILE 이 있을 때만."""
    path = os.environ.get("STATE_FILE")
    if not path:
        return {}
    try:
        raw = json.loads(Path(path).read_text(encoding="utf-8"))
    except Exception:
        return {}
    if not isinstance(raw, dict):
        return {}
    out: dict[str, str] = {}
    for k, v in raw.items():
        if isinstance(v, dict) and "value" in v:
            v = v["value"]
        if isinstance(v, (str, int, float, bool)):
            out[str(k)] = str(v)
    return out


def _pick_key(sec: str, it: dict) -> tuple[str, str, str]:
    return sec, str(it.get("oid") or ""), str(it.get("aid") or "")


def _selection_from_state(state: dict) -> dict[tuple, str | None] | None:
    """localStorage 값에서 '본문에 넣기' 선택만 건져낸다. 표시가 없으면 None."""
    sel: dict[tuple, str | None] = {}
    for k, v in state.items():
        k = str(k)
        if k.startswith("eb."):
            k = k[3:]
        if not k.startswith("sel."):
            continue
        body = k[len("sel."):]
        if ":" not in body or "-" not in body:
            continue
        sec, ident = body.split(":", 1)
        oid, _, aid = ident.rpartition("-")
        sel[(sec, oid, aid)] = v
    return sel or None


def build_email_draft(data: dict, selection: list | None = None,
                      state: dict | None = None, recipient: str = "",
                      subject: str = "", source: str = "default") -> dict:
    """브리핑 + 화면 선택 → 메일 제목·텍스트·HTML·그래픽 목록."""
    d = data or {}
    secs = d.get("sections") or {}
    to = (recipient or EMAIL_RECIPIENT).strip() or EMAIL_RECIPIENT

    # 선택: 화면이 보낸 것 > 저장된 값(localStorage) > 기본(전부 선택)
    # chosen[key] = None  → 기사의 기본 소제목 그대로
    # chosen[key] = [...] → 화면에서 고친 소제목(비어 있으면 소제목 없음)
    chosen: dict[tuple, list[str] | None] = {}
    for row in selection or []:
        try:
            sec, oid, aid = str(row[0]), str(row[1]), str(row[2])
        except Exception:
            continue
        raw_subs = row[3] if len(row) > 3 else None
        chosen[(sec, oid, aid)] = (None if raw_subs is None else
                                   [s.strip() for s in str(raw_subs).splitlines() if s.strip()])
    from_state = _selection_from_state(state or {}) if not chosen else None

    html_parts: list[str] = []
    text_lines: list[str] = []
    graphics: list[dict] = []
    counts: dict[str, int] = {}
    total = 0

    for i, n in enumerate(d.get("notice") or []):
        if i == 0:
            html_parts.append('<p style="margin:0;font-size:17px;line-height:1.8;font-weight:bold;color:#111111;">%s</p>' % _esc(n))
        elif i == 1:
            html_parts.append('<p style="margin:4px 0 0;font-size:15px;line-height:1.8;color:#B85C25;">%s</p>' % _esc(n))
        else:
            html_parts.append('<p style="margin:6px 0 0;font-size:15px;line-height:1.8;color:#555555;">%s</p>'
                              % _esc(n))
        text_lines.append(str(n))
    html_parts.append('<div style="height:16px;"></div>')
    text_lines.append("")

    for sec, label in EMAIL_SECTION_ORDER:
        s = secs.get(sec) or {}
        picked: list[tuple[dict, list[str]]] = []
        for it in s.get("items") or []:
            key = _pick_key(sec, it)
            subs: list[str] | None
            if chosen:
                if key not in chosen:
                    continue
                subs = chosen[key]
            elif from_state is not None:
                if from_state.get(key, "1") != "1":
                    continue
                subs = None
            else:
                subs = None
            if subs is None:
                subs = [str(x) for x in (it.get("subs") or [])]
            picked.append((it, subs))
        counts[sec] = len(picked)
        if not picked:
            continue
        total += len(picked)
        heading = "▶%s◀" % (s.get("label") or label)
        html_parts.append('<p style="margin:20px 0 6px;font-size:19px;line-height:1.7;font-weight:bold;color:#111111;letter-spacing:.02em;">%s</p>'
                          % _esc(heading))
        text_lines.append(heading)
        text_lines.append("")
        if sec == "graphic":
            html_parts.append('<p style="margin:0 0 10px;font-size:15px;line-height:1.85;color:#555555;">%s</p>'
                              % _esc(GRAPHIC_GUIDE))
            text_lines.append(GRAPHIC_GUIDE)
            text_lines.append("")

        for it, subs in picked:
            title = str(it.get("title") or "")
            url = str(it.get("url") or "")
            if sec == "graphic":
                image = str(it.get("image") or "")
                if image:
                    html_parts.append(
                        '<p style="margin:14px 0 6px;"><img src="%s" alt="%s" '
                        'style="display:block;width:100%%;max-width:700px;height:auto;border:1px solid #dddddd;"></p>'
                        % (_esc(image), _esc(title)))
                n_g = len(graphics) + 1
                graphics.append({
                    "n": n_g,
                    "title": title,
                    "press": str(it.get("press") or "연합뉴스"),
                    "published_label": str(it.get("published_label") or it.get("ago") or ""),
                    "page_url": url,
                    "image": image,
                    "filename": "graphic-%02d.jpg" % n_g,
                    "cid": "graphic-%02d" % n_g,
                })
                html_parts.append('<p style="margin:10px 0 3px;font-size:17px;font-weight:bold;line-height:1.75;color:#111111;">'
                                  '[그래픽] %s</p>' % _esc(title))
                text_lines.append("[그래픽] " + title)
                credit = "자료: %s · %s" % (it.get("press") or "연합뉴스",
                                          it.get("published_label") or it.get("ago") or "")
                html_parts.append('<p style="margin:0;font-size:15px;line-height:1.85;color:#555555;">%s</p>' % _esc(credit))
                text_lines.append(credit)
            else:
                html_parts.append('<p style="margin:18px 0 4px;font-size:18px;font-weight:bold;line-height:1.75;color:#111111;">'
                                  '%s</p>' % _esc(title))
                text_lines.append(title)
                for line in subs:
                    if not str(line).strip():
                        continue
                    html_parts.append('<p style="margin:0 0 1px;font-size:16px;color:#333333;line-height:1.9;">'
                                      '%s</p>' % _esc(line))
                    text_lines.append(str(line))
            html_parts.append('<p style="margin:4px 0 0;font-size:15px;line-height:1.85;word-break:break-all;">'
                              '<a href="%s" target="_blank" rel="noopener noreferrer" '
                              'style="color:#03C75A;text-decoration:none;">%s</a></p>'
                              % (_esc(url), _esc(url)))
            text_lines.append(url)
            html_parts.append('<div style="height:14px;"></div>')
            text_lines.append("")

    tags = "".join("#" + str(t) for t in (d.get("hashtags") or []))
    if tags:
        html_parts.append('<p style="margin:26px 0 0;font-size:15px;line-height:1.9;color:#03C75A;word-break:break-all;">'
                          '%s</p>' % _esc(tags))
        text_lines.append(tags)

    html_body = (
        '<!DOCTYPE html><html lang="ko"><head><meta charset="utf-8">'
        '<meta name="viewport" content="width=device-width, initial-scale=1"></head>'
        '<body style="margin:0;padding:0;background:#ffffff;">'
        '<div style="max-width:760px;margin:0 auto;padding:26px 20px 40px;'
        "font-family:'Malgun Gothic','Apple SD Gothic Neo','Noto Sans KR',sans-serif;"
        'font-size:16px;line-height:1.9;color:#222222;word-break:keep-all;">'
        + "".join(html_parts) + '</div></body></html>')

    return {
        "ok": True,
        "source": source,
        "recipient": to,
        "subject": (subject or str(d.get("title") or "[5분 경제] 오늘의 경제 브리핑"))[:200],
        "text": "\n".join(text_lines).strip("\n") + "\n",
        "html": html_body,
        "graphics": graphics,
        "counts": counts,
        "count": total,
        "date": str(d.get("date") or ""),
        "date_label": str(d.get("date_label") or ""),
        "briefing_fetched_at": str(d.get("fetched_at") or ""),
        "generated_at": _now_iso(),
        "send_note": EMAIL_SEND_NOTE,
    }


# ---------------------------------------------------------------- 라우트

@app.get("/")
def page():
    """로컬 미리보기용. 앱에서는 페이지 자체를 앱이 띄운다."""
    html = Path(__file__).with_name("index.html")
    if html.exists():
        return Response(html.read_text(encoding="utf-8"), mimetype="text/html; charset=utf-8")
    return Response("index.html not found", status=404)


@app.get("/api/load")
def api_load():
    now = datetime.now(KST)
    cached = _read_cache()
    if _fresh(cached, now):
        return jsonify(cached)
    try:
        data = collect(budget_s=8.4)
        _write_cache(data)
        return jsonify(data)
    except Exception as exc:  # noqa: BLE001
        if cached:
            payload = dict(cached)
            payload["stale"] = True
            payload["error"] = "새 수집 실패(%s). 저장된 최근 브리핑을 보여줍니다." % type(exc).__name__
            return jsonify(payload)
        return jsonify({"ok": False, "error": "네이버 뉴스를 수집하지 못했습니다: %s" % exc}), 503


@app.post("/api/refresh")
def api_refresh():
    body = request.get_json(silent=True) or {}
    budget = float(body.get("budget") or 8.4)
    try:
        data = collect(budget_s=budget)
        _write_cache(data)
        return jsonify(data)
    except Exception as exc:  # noqa: BLE001
        cached = _read_cache()
        if cached:
            payload = dict(cached)
            payload["stale"] = True
            payload["error"] = "새로 긁어오지 못했습니다(%s)." % type(exc).__name__
            return jsonify(payload)
        return jsonify({"ok": False, "error": str(exc)}), 503


@app.get("/api/email-draft")
def api_email_draft():
    """메일로 보낼 초안(제목·텍스트·HTML·그래픽 목록).

    화면이 마지막으로 남긴 선택을 쓰고, 없으면 저장된 값(localStorage)에서,
    그것도 없으면 전부 선택 상태로 만든다. 요청이 들어올 때마다 현재 브리핑으로 다시 만든다.
    """
    brief = _read_cache()
    if not brief or not brief.get("ok"):
        return jsonify({
            "ok": False,
            "error": "아직 저장된 브리핑이 없습니다. 미니앱을 열어 오늘 브리핑을 먼저 불러와 주세요.",
            "recipient": EMAIL_RECIPIENT,
            "generated_at": _now_iso(),
        })

    saved = _read_email_draft() or {}
    selection: list = []
    source = "default"
    recipient = EMAIL_RECIPIENT
    subject = ""
    age = None
    try:
        saved_at = datetime.fromisoformat(str(saved.get("saved_at") or ""))
        if saved_at.tzinfo is None:
            saved_at = saved_at.replace(tzinfo=KST)
        age = (datetime.now(KST) - saved_at).total_seconds()
    except Exception:
        age = None

    same_briefing = str(saved.get("briefing_fetched_at") or "") == str(brief.get("fetched_at") or "")
    force = request.args.get("force") == "1"
    if (not force) and saved.get("selection") and age is not None \
            and 0 <= age <= EMAIL_DRAFT_TTL and same_briefing:
        selection = list(saved.get("selection") or [])
        source = "page"
        recipient = str(saved.get("recipient") or EMAIL_RECIPIENT)
        subject = str(saved.get("subject") or "")

    draft = build_email_draft(brief, selection=selection, state=_state_values(),
                              recipient=recipient, subject=subject, source=source)
    # 선택이 하나도 안 남았으면(브리핑이 통째로 바뀐 경우) 전부 선택으로 다시 만든다.
    if draft["count"] == 0 and (selection or source != "default"):
        draft = build_email_draft(brief, selection=[], state={}, recipient=recipient,
                                 subject=subject, source="default")
        draft["note"] = "저장된 선택과 지금 브리핑이 맞지 않아 전부 선택한 초안을 만들었습니다."
    if saved.get("saved_at"):
        draft["selection_saved_at"] = str(saved.get("saved_at"))
    if source != "page":
        draft["note"] = draft.get("note") or (
            "화면에서 [메일 보내기]를 누른 기록이 없어 기본(전부 선택) 초안을 만들었습니다."
            if source == "default" else "화면에서 저장한 값으로 초안을 만들었습니다.")
    return jsonify(draft)


@app.post("/api/email-draft")
def api_email_draft_save():
    """[메일 보내기]를 누른 순간의 화면 상태를 저장한다.

    body: {"recipient":"...", "subject":"...", "fetched_at":"...",
           "selection":[[sec, oid, aid, "소제목1\\n소제목2"], ...]}
    """
    body = request.get_json(silent=True) or {}
    sel_raw = body.get("selection")
    rows: list[list[str]] = []
    for row in sel_raw or []:
        if isinstance(row, (list, tuple)) and len(row) >= 3:
            raw_subs = row[3] if len(row) > 3 else None
            rows.append([str(row[0])[:24], str(row[1])[:24], str(row[2])[:48],
                         None if raw_subs is None else str(raw_subs)[:600]])
        if len(rows) >= 400:
            break
    brief = _read_cache() or {}
    payload = {
        "recipient": str(body.get("recipient") or EMAIL_RECIPIENT)[:120],
        "subject": str(body.get("subject") or "")[:200],
        "briefing_fetched_at": str(body.get("fetched_at") or brief.get("fetched_at") or ""),
        "selection": rows,
        "saved_at": _now_iso(),
    }
    if not _write_email_draft(payload):
        return jsonify({"ok": False, "error": "초안을 저장하지 못했습니다."}), 500
    return jsonify({"ok": True, "saved_at": payload["saved_at"],
                    "selected": len(rows), "recipient": payload["recipient"],
                    "fetch": "api/email-draft"})


# ---------------------------------------------------------------- 그래픽 ZIP
# 응답 한도(192KB) 때문에 서버가 원본 16장을 한 파일로 돌려주기는 어렵다.
# 그래서 화면은 이미지를 하나씩 받아 페이지 안에서 ZIP을 만든다(원본 화질).
# 이 라우트는 밖에서 부를 때 쓰는 저용량판—예산 안에 들어오도록 폭·품질을 줄인다.

# 기본 180KB(미니앱 응답 한도). Render 웹에서는 환경변수로 더 큰 예산과 폭을 준다.
GRAPHIC_ZIP_BUDGET = int(os.environ.get("GRAPHIC_ZIP_BUDGET") or "180000")
GRAPHIC_ZIP_FIRST_WIDTH = int(os.environ.get("GRAPHIC_ZIP_FIRST_WIDTH") or "0")


def _zip_name(idx: int, title: str) -> str:
    name = re.sub(r'[\\/:*?"<>|\r\n\t]+', ' ', str(title or '')).strip()
    name = re.sub(r"\s+", "_", name).strip("._")
    if len(name) > 40:
        name = name[:40].rstrip("._")
    return "%02d_%s.jpg" % (idx, name or "graphic")


def _graphic_source_items() -> list[dict]:
    brief = _read_cache() or {}
    return list(((brief.get("sections") or {}).get("graphic") or {}).get("items") or [])


@app.get("/api/graphics-zip")
def api_graphics_zip():
    """그래픽 이미지를 ZIP 한 파일로. ?idx=0,3,5 (없으면 전부), ?w= 폭 강제."""
    items = _graphic_source_items()
    raw_idx = request.args.get("idx") or ""
    picked = [int(x) for x in re.findall(r"\d+", raw_idx)]
    if picked:
        items = [items[i] for i in picked if 0 <= i < len(items)]
    items = [it for it in items if it.get("image")]
    if not items:
        return jsonify({"ok": False, "error": "ZIP에 담을 그래픽이 없습니다."}), 404

    try:
        forced_w = int(request.args.get("w") or 0)
    except ValueError:
        forced_w = 0
    budget = GRAPHIC_ZIP_BUDGET
    if forced_w:
        budget = 3_000_000          # 폭을 지정하면 한도보다 화질을 우선한다(밖에서 쓰는 용도)

    # 1) 원본을 병렬로 받아 둔다(한 번만 받고 여러 폭으로 다시 인코딩)
    raws: dict[int, bytes] = {}
    ex = ThreadPoolExecutor(max_workers=6)
    try:
        futs = {ex.submit(_fetch_image, it["image"]): i for i, it in enumerate(items)}
        try:
            for fut in as_completed(futs, timeout=7.5):
                try:
                    raws[futs[fut]] = fut.result()
                except Exception:
                    continue
        except TimeoutError:
            pass
    finally:
        ex.shutdown(wait=False, cancel_futures=True)
    if not raws:
        return jsonify({"ok": False, "error": "이미지를 내려받지 못했습니다(원본 사이트 응답 없음)."}), 502

    steps = [(1200, 80), (900, 72), (640, 62), (480, 52), (400, 45), (320, 40), (260, 36)]
    if GRAPHIC_ZIP_FIRST_WIDTH > 0:
        steps = [(max(240, min(1600, GRAPHIC_ZIP_FIRST_WIDTH)), 86)] + steps
    if forced_w:
        steps = [(max(240, min(1600, forced_w)), 82)]
    blobs: list[tuple[int, bytes]] = []
    total = 0
    for width, quality in steps:
        blobs, total = [], 0
        for i, it in enumerate(items):
            raw = raws.get(i)
            if not raw:
                continue
            try:
                data = _render_image(raw, width, quality)
            except Exception:
                continue
            blobs.append((i, data))
            total += len(data)
        if total <= budget and len(blobs) == len(raws):
            break
    if total > budget:
        return jsonify({
            "ok": False,
            "error": "%d장을 한 ZIP으로 담기에는 응답 한도(%dKB)가 작습니다. "
                     "미니앱 화면의 [📦 그래픽 한 번에 받기] 버튼을 쓰면 원본 화질로 한 번에 받습니다."
                     % (len(items), max(1, budget // 1000)),
            "count": len(items),
        }), 413

    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_STORED) as zf:
        for i, data in blobs:
            zf.writestr(_zip_name(i + 1, items[i].get("title", "")), data)
    payload = buf.getvalue()
    stamp = (datetime.now(KST)).strftime("%Y%m%d")
    resp = Response(payload, mimetype="application/zip")
    resp.headers["Content-Disposition"] = (
        'attachment; filename="5min_economy_graphics_%s.zip"' % stamp)
    resp.headers["X-Graphic-Count"] = str(len(blobs))
    resp.headers["Cache-Control"] = "no-store"
    return resp


# ---------------------------------------------------------------- 그래픽 (PNG)

FONT_DIRS = [os.path.join(os.path.dirname(os.path.abspath(__file__)), "fonts"),
             os.environ.get("FONT_DIR", ""),
             "/usr/share/fonts", "/usr/local/share/fonts", os.path.expanduser("~/.fonts")]
SERIF_NAMES = ["NotoSerifCJKkr-Regular.otf", "NotoSerifCJK-Regular.ttc", "NanumMyeongjo.ttf",
               "NanumMyeongjo-Regular.ttf", "NanumMyeongjoBold.ttf", "NanumMyeongjo-Bold.ttf",
               "NotoSerifKR-Regular.otf"]
SANS_NAMES = ["NotoSansCJKkr-Regular.otf", "NotoSansCJK-Regular.ttc", "NanumGothic.ttf",
              "NanumGothic-Regular.ttf", "NanumGothicBold.ttf", "NanumGothic-Bold.ttf",
              "NotoSansKR-Regular.otf"]

_font_cache: dict[tuple[str, int], object] = {}
_font_paths: dict[str, str] = {}


def _find_font(names: list[str]) -> str | None:
    for base in FONT_DIRS:
        if not base or not os.path.isdir(base):
            continue
        for root, _dirs, files in os.walk(base):
            for name in names:
                if name in files:
                    return os.path.join(root, name)
    return None


def _font_path(kind: str) -> str | None:
    if kind in _font_paths:
        return _font_paths[kind] or None
    path = _find_font(SERIF_NAMES if kind == "serif" else SANS_NAMES)
    _font_paths[kind] = path or ""
    return path


def _font(kind: str, size: int):
    from PIL import ImageFont
    key = (kind, size)
    if key in _font_cache:
        return _font_cache[key]
    path = _font_path(kind)
    font = ImageFont.truetype(path, size) if path else ImageFont.load_default()
    _font_cache[key] = font
    return font


def _wrap(draw, text: str, font, max_w: int, max_lines: int = 4) -> list[str]:
    words = str(text).split()
    lines: list[str] = []
    cur = ""
    for w in words:
        trial = (cur + " " + w).strip()
        if draw.textlength(trial, font=font) <= max_w or not cur:
            if draw.textlength(trial, font=font) > max_w and not cur:
                # 한 단어가 너무 길면 글자 단위로 자른다
                piece = ""
                for ch in w:
                    if draw.textlength(piece + ch, font=font) > max_w:
                        lines.append(piece)
                        piece = ch
                    else:
                        piece += ch
                cur = piece
            else:
                cur = trial
        else:
            lines.append(cur)
            cur = w
        if len(lines) >= max_lines:
            break
    if cur and len(lines) < max_lines:
        lines.append(cur)
    if len(lines) == max_lines and words:
        joined = " ".join(lines)
        if len(joined) < len(" ".join(words)) - 1:
            lines[-1] = lines[-1][: max(1, len(lines[-1]) - 1)] + "…"
    return lines


def _title_banner(data: dict) -> bytes:
    from PIL import Image, ImageDraw
    W, H = 1200, 675
    navy, off, emerald, orange, muted = "#0F1F3D", "#FAF9F5", "#17A47B", "#E07B39", "#93A8C4"
    img = Image.new("RGB", (W, H), navy)
    d = ImageDraw.Draw(img)
    # 종이 질감 대신 얇은 격자선
    for y in range(0, H, 6):
        d.line([(0, y), (W, y)], fill=(19, 34, 62), width=1)
    m = 90
    d.rectangle([m, 74, W - m, 77], fill=emerald)
    d.text((m, 96), "5분 경제  |  WN", font=_font("sans", 34), fill=orange)
    d.text((W - m, 96), "DAILY ECONOMY BRIEF", font=_font("sans", 24), fill=muted, anchor="ra")

    d.text((m, 190), "%d년 %d월 %d일" % (int(data["date"][:4]), int(data["date"][5:7]), int(data["date"][8:10])),
           font=_font("serif", 104), fill=off, stroke_width=2, stroke_fill=off)
    d.text((m, 320), "%s  경제뉴스" % data.get("weekday", ""), font=_font("serif", 76),
           fill=off, stroke_width=1, stroke_fill=off)
    d.rectangle([m, 440, W - m, 441], fill=(48, 71, 110))
    counts = data.get("counts", {})
    line1 = "헤드라인 %d   ·   경제 %d   ·   금융 %d   ·   증권 %d" % (
        counts.get("headline", 0), counts.get("economy", 0),
        counts.get("finance", 0), counts.get("stock", 0))
    line2 = "글로벌 경제 %d   ·   부동산 %d" % (counts.get("global", 0),
                                          counts.get("realestate", 0))
    d.text((m, 462), line1, font=_font("sans", 30), fill=emerald)
    d.text((m, 506), line2, font=_font("sans", 30), fill=emerald)
    d.text((m, 588), "비상업 / 비광고 / 비수익      광고 X | 수익 X | 취미 O",
           font=_font("sans", 24), fill=muted)
    d.text((W - m, 588), "n.news.naver.com", font=_font("sans", 24), fill=muted, anchor="ra")
    buf = io.BytesIO()
    img.save(buf, format="PNG", optimize=True)
    return buf.getvalue()


def _item_card(data: dict, sec: str, idx: int) -> bytes:
    from PIL import Image, ImageDraw
    section = data.get("sections", {}).get(sec) or {}
    items = section.get("items") or []
    if idx < 0 or idx >= len(items):
        raise IndexError("no such item")
    item = items[idx]
    W, H = 1000, 560
    navy, off, emerald, orange, muted = "#0F1F3D", "#FAF9F5", "#17A47B", "#E07B39", "#93A8C4"
    img = Image.new("RGB", (W, H), navy)
    d = ImageDraw.Draw(img)
    for y in range(0, H, 6):
        d.line([(0, y), (W, y)], fill=(19, 34, 62), width=1)
    d.rectangle([0, 0, 10, H], fill=emerald)

    m = 62
    label = "▶ %s ◀" % section.get("label", "")
    d.text((m, 52), label, font=_font("serif", 34), fill=emerald, stroke_width=1, stroke_fill=emerald)
    cmt = item.get("comments")
    if cmt:
        badge = "댓글 %s" % cmt
        d.text((W - m, 58), badge, font=_font("sans", 24), fill=orange, anchor="ra")
    d.rectangle([m, 108, W - m, 109], fill=(48, 71, 110))

    title = item.get("title", "")
    size = 56
    while size > 30:
        f = _font("serif", size)
        lines = _wrap(d, title, f, W - 2 * m, max_lines=4)
        if len(lines) <= 3 or (len(lines) == 4 and size <= 40):
            break
        size -= 4
    f = _font("serif", size)
    lines = _wrap(d, title, f, W - 2 * m, max_lines=4)
    line_h = int(size * 1.34)
    top, bottom = 130, 448
    y = top + max(0, (bottom - top - len(lines) * line_h) // 2)
    for line in lines:
        d.text((m, y), line, font=f, fill=off, stroke_width=1, stroke_fill=off)
        y += line_h

    d.rectangle([m, 470, W - m, 470], fill=(48, 71, 110))
    meta = "  |  ".join(x for x in [item.get("press", ""), item.get("ago", "")] if x)
    d.text((m, 486), meta, font=_font("sans", 24), fill=muted)
    d.text((W - m, 486), "5분 경제 · WN", font=_font("sans", 24), fill=muted, anchor="ra")
    buf = io.BytesIO()
    img.save(buf, format="PNG", optimize=True)
    return buf.getvalue()


@app.get("/api/graphic")
def api_graphic():
    data = _read_cache() or {}
    if not data.get("ok"):
        now = datetime.now(KST)
        data = {"ok": True, "date": now.strftime("%Y-%m-%d"), "weekday": WEEKDAYS[now.weekday()],
                "counts": {}, "sections": {}}
    kind = request.args.get("kind", "title")
    try:
        if kind == "title":
            png = _title_banner(data)
            name = "title"
        elif kind == "item":
            sec = request.args.get("sec", "headline")
            idx = int(request.args.get("idx", "0"))
            png = _item_card(data, sec, idx)
            name = "%s-%d" % (sec, idx)
        else:
            return jsonify({"ok": False, "error": "unknown kind"}), 400
    except IndexError:
        return jsonify({"ok": False, "error": "item not found"}), 404
    except Exception as exc:  # noqa: BLE001
        return jsonify({"ok": False, "error": "graphic failed: %s" % exc}), 500
    resp = Response(png, mimetype="image/png")
    resp.headers["Cache-Control"] = "public, max-age=300"
    resp.headers["Content-Disposition"] = 'inline; filename="5min-economy-%s.png"' % name
    return resp


@app.get("/api/graphic-list")
def api_graphic_list():
    """그래픽 카드 목록(페이지가 미리보기를 만들 때 사용)."""
    data = _read_cache() or {}
    out = []
    for sec, section in (data.get("sections") or {}).items():
        cards = [{"sec": sec, "idx": i, "label": section.get("label", ""),
                  "title": it.get("title", ""), "comments": it.get("comments")}
                 for i, it in enumerate(section.get("items") or [])]
        out.append({"sec": sec, "label": section.get("label", ""), "cards": cards})
    return jsonify({"ok": True, "groups": out})


# ---------------------------------------------------------------- 이미지 프록시

# 인포그래픽 이미지가 올라오는 호스트만 통과시킨다 (네이버 이미지 CDN, 연합뉴스 등)
IMAGE_HOSTS = ("pstatic.net", "naver.net", "naver.com", "yna.co.kr")
IMG_CACHE = DATA_DIR / "img_cache"
MAX_IMAGE_BYTES = 185_000          # 미니앱 백엔드 응답 한도(192KB) 안쪽


def _image_host_ok(host: str) -> bool:
    host = (host or "").lower().rstrip(".")
    if not host or host.replace(".", "").isdigit():
        return False
    return any(host == d or host.endswith("." + d) for d in IMAGE_HOSTS)


def _prune_img_cache(keep: int = 320) -> None:
    try:
        files = sorted(IMG_CACHE.glob("*.jpg"), key=lambda p: p.stat().st_mtime)
        for old in files[:-keep] if len(files) > keep else []:
            old.unlink(missing_ok=True)
    except Exception:
        pass


def _img_file(url: str, width: int) -> Path:
    import hashlib
    digest = hashlib.sha1((url + "|%d" % width).encode("utf-8")).hexdigest()[:24]
    return IMG_CACHE / ("%s-%d.jpg" % (digest, width))


def _fetch_image(url: str) -> bytes:
    from urllib.parse import urlsplit
    parts = urlsplit(url)
    if parts.scheme not in ("http", "https"):
        raise ValueError("scheme")
    host = parts.hostname or ""
    if not _image_host_ok(host):
        raise ValueError("host")
    referer = "https://www.yna.co.kr/" if host.endswith("yna.co.kr") else "https://n.news.naver.com/"
    h = {"Referer": referer, "Accept": "image/avif,image/webp,image/*,*/*;q=0.8"}
    r = _session().get(url, headers=h, timeout=6)
    if r.status_code != 200:
        raise RuntimeError("HTTP %s" % r.status_code)
    ctype = (r.headers.get("Content-Type") or "").lower()
    if "image" not in ctype and not url.lower().endswith((".jpg", ".jpeg", ".png", ".gif")):
        raise RuntimeError("not an image")
    return r.content


def _render_image(raw: bytes, width: int, q_start: int = 82) -> bytes:
    """인포그래픽을 폭 width 로 줄여 JPEG 로 만든다. 글자가 읽히도록 품질은 82부터 낮춰 간다."""
    from PIL import Image
    img = Image.open(io.BytesIO(raw))
    if img.mode in ("P", "RGBA", "LA", "CMYK"):
        img = img.convert("RGB")
    elif img.mode != "RGB":
        img = img.convert("RGB")
    if width and img.width > width:
        h = max(1, int(img.height * width / float(img.width)))
        img = img.resize((width, h), Image.LANCZOS)
    buf = None
    for quality in (q_start, q_start - 8, 70, 64, 58):
        buf = io.BytesIO()
        img.save(buf, format="JPEG", quality=quality, optimize=True, progressive=True)
        if buf.tell() <= MAX_IMAGE_BYTES:
            break
    return buf.getvalue()


def _hi_res(url: str) -> str | None:
    """연합뉴스 그래픽은 _P1(작은 본문용)과 _P4(큰 원본)가 같이 올라온다."""
    m = re.search(r"_P1\.(jpg|jpeg|png)$", url, re.I)
    if not m:
        return None
    return url[:m.start()] + "_P4." + m.group(1)


@app.get("/api/proxy-image")
def api_proxy_image():
    """외부 인포그래픽 이미지를 받아 와 캐시하고 내어준다(핫링크 차단·용량 문제 대응)."""
    from urllib.parse import unquote
    url = unquote(request.args.get("url", "")).strip()
    try:
        width = int(request.args.get("w", "1200"))
    except ValueError:
        width = 1200
    width = max(240, min(1600, width))
    full = request.args.get("full") == "1"
    if not url.startswith(("http://", "https://")):
        return jsonify({"ok": False, "error": "bad url"}), 400
    path = _img_file(url + ("#full" if full else ""), width)
    try:
        if path.exists() and path.stat().st_size > 512:
            png = path.read_bytes()
        else:
            raw = None
            if full:
                big = _hi_res(url)
                if big:
                    try:
                        raw = _fetch_image(big)
                    except Exception:
                        raw = None
            if raw is None:
                raw = _fetch_image(url)
            png = _render_image(raw, width, 86 if full else 82)
            try:
                IMG_CACHE.mkdir(parents=True, exist_ok=True)
                tmp = path.with_suffix(".tmp")
                tmp.write_bytes(png)
                tmp.replace(path)
                _prune_img_cache()
            except Exception:
                pass
    except ValueError as exc:
        return jsonify({"ok": False, "error": "blocked: %s" % exc}), 400
    except Exception as exc:  # noqa: BLE001
        return jsonify({"ok": False, "error": "image failed: %s: %s" % (type(exc).__name__, exc)}), 502
    resp = Response(png, mimetype="image/jpeg")
    resp.headers["Cache-Control"] = "public, max-age=3600"
    return resp


@app.get("/healthz")
def healthz():
    brief = _read_cache() or {}
    return jsonify({
        "ok": True,
        "service": "5min-economy",
        "has_briefing": bool(brief.get("ok")),
        "date": brief.get("date", ""),
        "fetched_at": brief.get("fetched_at", ""),
        "font_serif": bool(_font_path("serif")),
        "font_sans": bool(_font_path("sans")),
    })


if __name__ == "__main__":
    app.run(host="0.0.0.0", port=int(os.environ.get("PORT") or 8090), debug=True)
