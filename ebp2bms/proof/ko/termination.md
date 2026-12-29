[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/termination.md) | [Chinese (Traditional)](../zh-Hant/termination.md) | [English](../en/termination.md) | [Japanese](../ja/termination.md) | [Korean](../ko/termination.md)

# 표준 트리오 수열의 종료성

[주요 정리 목록](../../README-ko.md#주요-정리)

$`M_0\in\mathcal S`$ 이라 하자. 각 단계에서 임의의 자연수 $`n_i`$ 를 골라 $`M_{i+1}=M_i[n_i]`$ 로 놓고 빈 행렬이 나오면 멈춘다.
이때 $`n_i`$ 를 어떻게 고르든 유한 번 만에 멈춘다.

## 증명

먼저 전개 결과가 끝점 $`S`$ 로 되돌아가지 않음을 확인한다.

- $`M=S`$ 이면 $`S[n]`$ 의 열 개수는 $`1+3n`$ 이다. $`S`$ 는 열이 $`5`$ 개이고 $`1+3n=5`$ 을 만족하는 자연수 $`n`$ 은 없다.
- $`M\in\mathcal M`$ 이고 $`M\ne\varnothing`$ 이면 [감소성](complete.md)에 의해 $`M[n]`$ 은 평가값을 갖는다. [끝점에는 평가값이 없으므로](image.md) $`M[n]\ne S`$ 이다.

전개가 무한히 계속된다고 가정하자. $`M_0=S`$ 인 경우에도 $`M_1`$ 부터는 모두 $`\mathcal M`$ 에 속하고 어느 것도 빈 행렬이 아니다. 따라서 다음 수열을 얻는다.

```math
E(M_1)\gt E(M_2)\gt E(M_3)\gt \cdots
```

이는 가산 표준항의 무한 하강열이다. 표준항 순서의 정초성에 모순이므로 전개는 유한 번 만에 멈춘다.
비어 있지 않은 행렬은 반드시 전개할 수 있으므로 멈출 때의 행렬은 $`\varnothing`$ 이다.

### 이 논증에 사용한 전제

[평가의 감소성](complete.md)을 이끌어 내는 단계에서 세 행 행렬 전개의 알려진 정초성을 귀납법에 사용한다.
따라서 여기서 보인 것은 감소성이 종료성을 함의한다는 사실과 이를 표준 행렬에 적용한 결과이다.
행렬의 정초성을 미리 사용하지 않고 종료성을 구성적으로 증명하는 [원래의 과제](../../../README-ko.md#종료성에-대한-구성적-증명)는 남아 있다.

## Lean 링크

- [행렬의 정초성 도입](../../lean/Inverse.lean#L211)
- [표준항의 정초성](../../../Ytosk/lean/Ytosk/WF.lean#L272)
- [평가의 감소성](../../lean/Inverse/Correspondence.lean#L17)
- [끝점을 포함하는 종료성으로의 귀착](../../../Ytosk/lean/Ytosk/V3Top.lean#L611)
