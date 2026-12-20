# 5분 경제 · 블로그 오토 데일리 (PC 웹)

네이버 경제뉴스(헤드라인·경제·금융·증권·글로벌 경제·부동산)와 `[그래픽]` 데일리를 모아
블로그에 복사·붙여넣기 할 수 있게 정리해 주는 Flask 웹앱입니다.

- 원본 미니앱: Pickle 미니앱 `7a25f6d2-e999-4295-b3e6-d059124dda7e` (`mini-apps/economy-briefing/`)
- Render Web Service (Free): `https://5min-economy.onrender.com`

## 실행

```bash
pip install -r requirements.txt
gunicorn app:app --bind 0.0.0.0:$PORT --workers 2 --threads 4 --timeout 60
```

## 주요 경로

| 경로 | 설명 |
| --- | --- |
| `GET /` | PC 웹 화면 (`index.html`) |
| `GET /api/load` | 3시간 이내 캐시가 있으면 즉시, 없으면 새로 수집 (약 8.4초) |
| `POST /api/refresh` | 지금 네이버 뉴스를 다시 수집 |
| `GET /api/proxy-image?url=&w=` | 인포그래픽 이미지 프록시 (naver/yna 호스트만) |
| `GET /api/graphic?kind=title` / `kind=item&sec=&idx=` | 제목·기사 카드 PNG |
| `GET /api/graphics-zip` | 그래픽 데일리 이미지 ZIP |
| `GET /api/graphic-list` | 그래픽 카드 목록 |
| `GET /api/email-draft`, `POST /api/email-draft` | 메일 초안(선택 저장) |
| `GET /healthz` | 헬스체크 |

## Render 환경변수

- `GRAPHIC_ZIP_BUDGET=60000000` — ZIP 응답 용량 예산 (미니앱은 192KB 한도 때문에 180000)
- `GRAPHIC_ZIP_FIRST_WIDTH=1400` — ZIP 이미지 첫 인코딩 폭
- `DATA_DIR` (선택) — 캐시 파일 저장 위치. 기본은 현재 작업 디렉터리(임시 디스크).

## 한글 폰트

`/api/graphic` PNG 생성에는 `fonts/`의 NanumGothic·NanumMyeongjo(Regular/Bold, OFL 라이선스)를 씁니다.
