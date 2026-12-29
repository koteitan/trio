[← Back](../README.md) | [Chinese (Simplified)](OmegaPartition-zh-Hans.md) | [Chinese (Traditional)](OmegaPartition-zh-Hant.md) | [English](OmegaPartition.md) | [Japanese](OmegaPartition-ja.md) | [Korean](OmegaPartition-ko.md)

# 첨자 omega+1까지의 구간

[첨자별 변환](Index-ko.md) | [첨자 epsilon_0까지의 구간](Shield-ko.md) | [전역에서 남은 명제](Width-ko.md)

w는 omega, W_i = psi_i(0), U(x) = psi_w(x)라 하자. U^m은 m번 반복을 나타낸다.
행렬의 대소에는 표준 행렬의 사전식 순서를 쓴다. 제1성분으로 부모와 자식 관계를 정한다.

## 조건 없이 얻는 상계

B(m)을 000 111 뒤에 (2,1,0)부터 (m+1,1,0)까지 순서대로 나열한 행렬이라 하자. m >= 1이라 하자.
아래 각 행에서 표준 행렬 M이 왼쪽 상단 미만인 것과 M 자신을 포함한 모든 전개 결과의 ytosk 값이 오른쪽 상단 미만인 것이 동치다. 상단의 행렬 자체는 오른쪽의 값을 갖는다.

| 행렬의 상단 | 항의 상단 | 증명 |
|---|---|---|
| B(m) | P(m) = psi_0(U^m(W_1)) | [separates](OmegaSeparation.lean) |
| B(m) 111 | T(w,m) = psi_0(U^(m+1)(0)) | [inside_tag](OmegaIntervals.lean) |
| 000 111 210 320 | A(w+1) = psi_0(W_(w+1)) | [inside_wall](OmegaIntervals.lean) |

B(m)은 맨 아래 행의 행렬을 복사 횟수 m으로 전개한 결과다. 사이에 B(m) 111이 들어가며 P(m) < T(w,m) < P(m+1)이다.

### 열의 조건

각 열 i에 0 이상 m 이하의 레이블 f(i)를 할당한다. 다음 조건을 만족하는 할당이 존재함을 Fits m이라 쓴다.

- 제3성분이 1이면 f(i) > 0으로 한다.
- f(i) = 1이면 모든 자식의 제2성분을 0으로 한다.
- f(i) > 0이고 자식 j의 제2성분이 부모의 제2성분 이상이면 부모와 자식의 제2성분이 같고 자식의 제3성분이 0이며 0 < f(j) < f(i)여야 한다.

[fits_iff](OmegaLayers.lean) 는 Fits m이 B(m) 미만인 것과 동치임을 보인다. 어떤 m에 대해 Fits m을 만족하면, 그리고 그때만 A(w+1)의 상 미만이 된다.
[short_iff](OmegaShort.lean) 는 Fits (m+1)에 ‘레이블 1인 열은 제3성분이 0이며 첨자 상승도 없다’는 조건을 추가하면 B(m) 111 미만인 것과 동치가 됨을 보인다.

이 범위에서는 [subscript](OmegaIndices.lean) 에 의해 각 열의 v는 제3성분이 1이거나 첨자 상승이 있으면 w, 그 외에는 제2성분이다. w인 열에서 w인 자식으로 가면 레이블이 반드시 감소한다. 유한 첨자 표준화에서는 인수 안에서 항이 나올 수 있다. [Below.fold와 upper_fold](OmegaBound.lean)는 이 경우도 포함하여 상계를 보인다.

[omega_column](OmegaFold.lean) 에 의해 첨자가 w인 열의 값은 자식의 값을 왼쪽부터 차례로 sumN으로 더하고 U를 적용한 것과 같다. 또한 그 열의 값이 표준항인 것과 합이 표준항인 것은 동치다.
[subscripts_sorted](OmegaSiblings.lean) 는 부모가 같은 열들의 v가 왼쪽에서 오른쪽으로 증가하지 않음을 보인다. 어느 쪽도 순위 보존을 가정하지 않는다.

## 순위 보존까지 남은 증명

[partition](OmegaPartition.lean) 는 A(w+1)의 상 아래의 모든 행렬에서 증명을 완성하는 것과 다음 각 구간에서 [Bridge](OmegaBridge.lean) 를 보이는 것이 동치임을 증명한다.

| 구간 | 행렬의 하단과 상단 | 항의 하단과 상단 |
|---|---|---|
| First | [D](Grove-ko.md) 부터 B(2) | [c](Grove-ko.md) 부터 P(2) |
| Left n | B(n+2)부터 B(n+2) 111 | P(n+2)부터 T(w,n+2) |
| Right n | B(n+2) 111부터 B(n+3) | T(w,n+2)부터 P(n+3) |

n은 0 이상이다. Bridge의 내용은 다음과 같다.

> 행렬 M은 양 끝을 제외한 구간 안의 표준 행렬이고 a는 하단을 제외하고 상단을 포함하는 구간 안의 가산 표준항으로 [critical](Width-ko.md) 를 만족한다고 하자. a의 기본열 항 중 하단을 초과하는 것들이 모두 행렬 하단보다 크고 M보다 작은 행렬의 값으로 나타난다면 a도 행렬 하단보다 크고 M 이하인 행렬의 값으로 나타난다.

이 조건은 각 구간 내부에서 조사할 수 있으며 서수를 쓰지 않는다. 조건 자체의 증명은 남아 있다. 모든 구간에서 성립하면 [rank_at과 tower_at](OmegaPartition.lean)에 의해 원래 변환의 첨자 w+1에서의 순위 보존 및 모든 T(w,m)에서의 순위 보존이 따른다.

[arch_partition](ArchCut.lean) 에 의해 First는 하단을 [000 111 210 200 200](Arch-ko.md) 와 그 값 psi_0(U(W_w+2))로 올린 BeyondArch와 동치다.
