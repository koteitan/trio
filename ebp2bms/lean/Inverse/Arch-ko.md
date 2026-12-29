[← Back](../README.md) | [Chinese (Simplified)](Arch-zh-Hans.md) | [Chinese (Traditional)](Arch-zh-Hant.md) | [English](Arch.md) | [Japanese](Arch-ja.md) | [Korean](Arch-ko.md)

# 000 111 210 200 200까지의 역함수와 순위 보존

[앞 구간](Grove-ko.md) | [첨자 omega+1까지 남은 구간](OmegaPartition-ko.md) | [Lean 정리](ArchCut.lean)

w는 omega, W_i = psi_i(0), U(x) = psi_w(x)라 쓴다.
상단은 다음 행렬과 항이다.

    M = 000 111 210 200 200
    C = psi_0(U(W_w + 2))

[Arch.run_iff](ArchCut.lean) 는 M 이하의 모든 표준 행렬과 C 이하의 모든 가산 표준항 사이에서 구간용 역함수 segment.run?가 ytosk의 Val과 일치함을 보인다.
같은 파일의 rank_val로 출력 행렬의 bmsAllL 2에 의한 순위가 입력 항의 Term.val과 같음을 보였다.
locate_iff_rank는 입력 항이 C 이하이거나 후보 행렬이 M 이하면 SRO에서 출발한 접두사 탐색이 그 행렬을 반환하는 것과 순위의 일치가 동치임을 보인다.

## 상단을 두 번 전개하기

    t = U(W_w + 1)
    R = U(W_w)
    L(h,m) = 000 (111 210 200)^h (111 210)^m

여기서 ^h는 열의 묶음을 h번 나열함을 뜻한다.
[child와 descend](ArchLine.lean)에 의해 M[h] = L(h,0), L(h+1,0)[m] = L(h,m)이다.
[ArchTop](ArchTop.lean) 에서 다음 대응을 증명했다. h >= 1, m >= 0이라 하자.

| 행렬 | ytosk의 값 | 정리 |
|---|---|---|
| L(h,0) | psi_0(t*h) | triples_tree |
| L(h,m+1) | psi_0(t*h + R*m + U(W_1)) | line_tree |
| L(h,m+1) 111 | psi_0(t*h + R*(m+1)) | tail_tree |

h = 0일 때 아래 두 행은 [FanTop](FanTop.lean) 에서 다뤘다.
마지막 111의 효과는 바로 앞 열에 달려 있다. L(h,0)에서는 W_w가 합에 더해진다. L(h,m+1)에서는 바로 앞의 210이 올라가 U(W_1)이 R로 바뀌고 마지막 111 자체는 합에 들어가지 않는다.
[seedArg](ArchDiagonal.lean) 는 이 구분을 이용하여 210 전개에 대응하는 기본열의 첫 항을 정한다.

[arch_partition](ArchCut.lean) 에 의해 A(w+1) 미만의 증명에 남는 첫 구간의 하단을 M으로 올릴 수 있다. M보다 위인 일반적인 경우는 아직 증명되지 않았다.
