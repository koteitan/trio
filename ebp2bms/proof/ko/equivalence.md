[← Back](../../README.md) | [Chinese (Simplified)](../zh-Hans/equivalence.md) | [Chinese (Traditional)](../zh-Hant/equivalence.md) | [English](../en/equivalence.md) | [Japanese](../ja/equivalence.md) | [Korean](../ko/equivalence.md)

# 번역 사상과 평가 사상의 전단사성

[주요 정리 목록](../../README-ko.md#주요-정리)

$`F:\mathcal P\to\mathcal M`$ 와 $`E:\mathcal M\to\mathcal P`$ 는 서로의 역함수이다.

```math
E\circ F=\mathrm{id}_{\mathcal P},\qquad F\circ E=\mathrm{id}_{\mathcal M}.
```

## 증명

[평가 정리](complete.md)로 $`E(M)\in\mathcal P`$ 가 유일하게 정해지고 [탐색 정리](graph.md)로 $`F(X)\in\mathcal M`$ 가 유일하게 정해진다.
같은 동치식 $`F(X)=M\iff E(M)=X`$ 을 두 방향으로 사용한다.

- $`X\in\mathcal P`$ 에 대해 $`M=F(X)`$ 라 놓는다. 좌변이 성립하므로 우변에서 $`E(F(X))=X`$ 을 얻는다.
- $`M\in\mathcal M`$ 에 대해 $`X=E(M)`$ 라 놓는다. 우변이 성립하므로 좌변에서 $`F(E(M))=M`$ 을 얻는다.

$`F(X)=F(Y)`$ 이면 양변에 $`E`$ 를 적용하여 $`X=Y`$ 를 얻으므로 $`F`$ 는 단사이다.
임의의 $`M\in\mathcal M`$ 에 대해 $`E(M)`$ 이 그 원상이므로 $`F`$ 는 전사이다. $`E`$ 도 마찬가지다.

특히 $`E(\varnothing)=0`$ 에서 $`F(0)=\varnothing`$ 을 얻는다.

## Lean 링크

- [전단사](../../lean/Inverse/Correspondence.lean#L57)
- [양방향 왕복](../../lean/Inverse/Correspondence.lean#L69)
- [역함수를 갖춘 대응](../../lean/Inverse/Correspondence.lean#L78)
