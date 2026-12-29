[← Back](../README.md) | [Chinese (Simplified)](Pier-zh-Hans.md) | [Chinese (Traditional)](Pier-zh-Hant.md) | [English](Pier.md) | [Japanese](Pier-ja.md) | [Korean](Pier-ko.md)

# (000)(111)(210)을 포함하는 구간

[순위의 증명](../../../rank.md) | [앞 구간](Mountain-ko.md) | [계산 예시](PierExamples.lean)

W_a = psi_a(0), b = psi_w(W_1), P = (000)(111)(210)이라 하자.
다음 두 구간에서 양 끝을 포함한 역변환과 순위 보존을 Lean으로 증명했다.

| 구간 | 상단의 원상 | 역변환 |
|---|---|---|
| 0부터 psi_0(b) | P | [Beacon.segment.run?](BeaconCut.lean) |
| 0부터 psi_0(b + psi_1(b)) | P (110)(221)(310) | [PierCut.segment.run?](PierCut.lean) |

두 경우 모두 run_iff로 ytosk의 Val과의 동치, rank_val로 googology-lean의 bmsAllL 2의 순위와 Term.val의 일치, search_iff로 SRO에서의 탐색과의 동치를 보인다. 이 정리들은 구간 밖의 감소성이나 공종성을 가정하지 않는다.

## 끝의 (210) 전개

t(0) = 0, t(n+1) = psi_0(psi_w(t(n)))이라 하자.
[Beacon.run_tower](BeaconCut.lean) 는 t(n)의 원상이 P의 제n전개임을 보인다.

| n | P의 제n전개 |
|---|---|
| 0 | 빈 행렬 |
| 1 | (000)(111) |
| 2 | (000)(111)(200)(311) |
| 3 | (000)(111)(200)(311)(400)(511) |

[Beacon.step](Beacon.lean) 는 이 표의 다음 행을 만드는 연산을 일반화한다.
앞 행의 모든 열의 제1성분에 2를 더하고 맨 앞에 (000)(111)을 놓는다.
항 쪽에서는 psi_0(b)의 기본열 제n항이 t(n+1)이 된다.
따라서 전개 번호와 기본열 번호가 1 어긋난다.

## 앞에 다른 행렬이 있는 경우

[PierTree.lean](PierTree.lean) 에서는 P를 [Pier.Start](Pier.lean) 를 만족하는 임의의 접두사로 대체했다.
[Gaps.High.pier](PierGaps.lean) 는 이를 (000)(111)(211)로 시작하는 High의 모든 접두사에 적용한다.

전역에 대해서는 [Gaps.complete_above_pier](PierGaps.lean) 의 세 가정이 남는다.
특히 끝의 (110)(221)(320)을 전개하면 (110)(221)(310)(421)처럼 표지 아래에 다시 표지가 나타난다. 이때 위 표의 점화식을 그대로 쓸 수 없다.
