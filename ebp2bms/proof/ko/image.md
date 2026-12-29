[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/image.md) | [Chinese (Traditional)](../zh-Hant/image.md) | [English](../en/image.md) | [Japanese](../ja/image.md) | [Korean](../ko/image.md)

# 모든 세 행 행렬의 집합에서 상의 특성화

[주요 정리 목록](../../README-ko.md#주요-정리)

모든 세 행 행렬의 집합을 $`\mathcal A=\bigcup_{\ell\geq 0}(\mathbb N^3)^\ell`$ 라 하자.
$`F`$ 의 값을 $`\mathcal A`$ 의 원소로 보면 다음과 같다.

```math
M\in F(\mathcal P)\iff M\in\mathcal S\ \land\ M\ne S.
```

## 증명

### 필요성

$`M=F(X)`$ 라 하자. 탐색은 $`S`$ 에서 시작하고 단계마다 행렬을 그 전개 결과로 대체한다. 따라서 [표준 트리오 수열의 정의](tss.md#표준-트리오-수열)에 의해 모든 후보가 $`\mathcal S`$ 에 속한다.
탐색은 $`S`$ 자체를 답으로 반환하지 않는다. 따라서 $`M\in\mathcal S\setminus\{S\}`$ 이다.

### 충분성

$`M\in\mathcal S`$ 이고 $`M\ne S`$ 이라 하자. 이때 $`M\in\mathcal M`$ 이므로 $`X=E(M)`$ 은 가산 표준항이다.
[전단사](equivalence.md)에 의해 $`F(X)=F(E(M))=M`$ 이다.

### 끝점을 제외하는 이유

$`S`$ 에서는 첨자와 열의 값 사이에 순환 의존성이 생긴다. 열 번호를 $`0`$ 부터 세면 다음과 같다.

- $`v_1`$ 는 $`C_2=B_1`$ 를 통해 열 $`2`$ 의 자식의 값 $`o_3`$ 을 사용한다.
- $`o_3`$ 은 $`v_3`$ 를 사용한다.
- $`P_1(3)=0`$ 이고 $`U(3)=1`$ 이므로 $`v_3`$ 는 $`v_1`$ 를 사용한다.

따라서 의존 순서를 나타내는 번호에 대해 $`h(v_1)\gt h(o_3)\gt h(v_3)\gt h(v_1)`$ 이어야 하므로 모순이다.
이 때문에 $`S`$ 자체에는 평가값을 부여할 수 없다.

## Lean 링크

- [끝점에 대한 평가가 존재하지 않음](../../../Ytosk/lean/Ytosk/Val.lean#L189)
- [세 행 행렬로의 매장과 상](../../lean/Inverse.lean#L1109)
- [상의 특성화](../../lean/Inverse/Correspondence.lean#L182)
