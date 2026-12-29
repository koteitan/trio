[← Back](./) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# 트리오 수열 체계의 종료성에 대한 구성적 증명(미완성)

## 과제와 성과

| 과제 | 상태 |
|---|---|
| [트리오 수열 체계의 종료성에 대한 구성적 증명](#종료성에-대한-구성적-증명) | 미완성 |
| [확장 부흐홀츠 ψ에서 트리오 수열 체계로의 번역 사상](ebp2bms/README-ko.md) | 형식 증명 완료 |

번역 사상의 대상은 가산 표준 ψ항과 SRO 미만의 표준 트리오 수열이다.
[주요 정리와 증명](ebp2bms/README-ko.md#주요-정리)에서는 양방향 변환과 순위의 일치를 다룬다.
[Python 구현](ebp2bms/python/README-ko.md)으로 구체적인 예를 계산할 수 있다.

<a id="종료성에-대한-구성적-증명"></a>

## 종료성에 대한 구성적 증명(미완성)

[Lean 코드](lean/) · [증명의 구성](lean/Final.lean) · [연구 기록](STATUS.md)

[쌍 수열의 종료성 증명](https://github.com/koteitan/yet-another-pss-proof)에 이어,
세 행 바시쿠 행렬의 전개가 반드시 멈춘다는 것을 구문론적으로 증명하는 것이 목표다.
먼저 제 $`3`$ 성분 $`z`$ 가 $`z\lt 2`$ 를 만족하는 범위를 다룬다.

생성원은 제 $`3`$ 성분을 $`1`$ 에서 잘라 낸 대각 수열이다. $`v\geq 1`$ 에 대해 다음과 같다.

```math
(0,0,0)(1,1,1)(2,2,2)[v]
=(0,0,0)(1,1,1)\cdots(v,v,1).
```

여기서 $`v`$ 는 복사 횟수다. 이 단편은 BM4-Analysis에서 $`\psi(K)`$ (약콤팩트 기수)까지 이르는 주된 경로를 포함한다.
전개 규칙은 Koteitan의 「[바시쿠 행렬의 수학적 정의](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義)」 중 BM4 절을 따른다. 상승 행렬 $`A_{xy}`$ 도 그곳에서 정의한다.

- [lean/](lean/) 에는 종료성의 구성적 증명을 위한 형식화가 있다.
- [tools/](tools/) 에는 BM4 실행 모형과 검증 프로그램이 있다.

## 자료

- [bms2dbms/tools/README.md](bms2dbms/tools/README.md) — CLI `bms2dbms` / `dbms2yseq` / `bms2yseq`
  (BMS 2행 표준형 <-> DBMS 표준형 <-> Y 수열) 사용법([English](bms2dbms/tools/README-en.md)),
  [algorithm.md](bms2dbms/tools/algorithm.md) — 변환 알고리즘과 증명된 결과
  （[English](bms2dbms/tools/algorithm-en.md)）
- [dom.md](dom.md) — 확장 부흐홀츠 OCF의 `dom` 함수와 BM4 전개 분기의 대응
- `tools/normalize_sheet.py` — BM4-Analysis 시트의 레이블 형식만 정규화하여
  `tmp/fixed-sheet/` (버전 관리 제외)와 `tools/omega_alpha_rows.tsv` 를 생성한다.
- 확장 부흐홀츠 $`\psi`$ ↔ **DBMS 3행**
  — $`\alpha\lt \varepsilon_0`$ [대응표 1](ebp2dbms/sheet/1/README.md) / $`\varepsilon_0\leq\alpha`$ [대응표 2](ebp2dbms/sheet/2/README.md)
  ([English](ebp2dbms/sheet/1/README-en.md)). 변환 함수는
  [MrredsharkFan의 `bmsToDbms`](https://github.com/MrredsharkFan/w-Y-global-lngi)이다.
- 확장 부흐홀츠 $`\psi`$ ↔ 트리오 수열
  — 대응표
  $`M\leq\psi_0(\Omega_\omega)`$ [대응표 0](ebp2bms/sheet/0/README.md) /
  $`\psi_0(\Omega_\omega)\leq M\lt \psi_0(\Omega_{\varepsilon_0})`$ [대응표 1](ebp2bms/sheet/1/README.md) /
  $`\psi_0(\Omega_{\varepsilon_0})\leq M\leq\psi_0(\Omega_\Lambda)`$ [대응표 2](ebp2bms/sheet/2/README.md),
  $`\alpha\lt \varepsilon_0`$ [알고리즘 1](ebp2bms/algorithm/1/README.md) / $`\varepsilon_0\leq\alpha\lt \Lambda`$ [알고리즘 2](ebp2bms/algorithm/2/README.md)
  （[English](ebp2bms/sheet/0/README-en.md)）
