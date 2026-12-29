[← Back](../README.md) | [Chinese (Simplified)](Weak-zh-Hans.md) | [Chinese (Traditional)](Weak-zh-Hant.md) | [English](Weak.md) | [Japanese](Weak-ja.md) | [Korean](Weak-ko.md)

# ytosk の評価と BMS の階数が一致する範囲

[次の区間](Grove-ja.md) | [前の区間](Fan-ja.md) | [探索の正しさ](Locate-ja.md) | [区間の証明](WeakFaceCut.lean) | [全域の目標](Forest.lean)

## 証明した区間

列を 3 桁で書く。w を omega、W_i を psi_i(0)、+ を順序数の和とする。

    F = 000 111 210 200
    R = 110 221 320 300
    C = F R 210
    D = F R 210 300
    t = psi_w(W_w + 1)
    v = psi_0(t + psi_1(t + W_1))
    u = psi_0(t + psi_1(t + psi_1(1)))

[Stairs.run_iff](WeakFaceCut.lean) は、0 から u までの全区間について、区間用の逆写像が M を返すことと、M が D 以下の標準行列で入力項を ytosk の Val で表すことの同値を示す。両端を含む。

- Stairs.rank_val はこの区間で入力項の Term.val と出力行列の bmsAllL 2 による階数が等しいことを示す。
- Stairs.locate_iff_rank は入力項が u 以下か、候補行列が D 以下なら、接頭辞探索がその行列を返すことと階数の一致が同値になることを示す。
- Stairs.steps と Stairs.fs_eq より、任意の k について D[k] の値が u[k] になる。

## 列を繰り返す場合

自然数 k, n に対し、次の行列と項が対応する。列の右の ^ はその列を指定回数だけ並べることを表す。

    M(k,n) = F R 210^k 200^n
    a(k,n) = psi_0(t + psi_1(t + W_1 * k + n))

Stairs.point_tree は評価と全ての展開先についての証明を与える。Stairs.point_run は a(k,n) を接頭辞探索に渡すと M(k,n) が得られることを示す。M(k,n) は全て D より小さい。D[k] は M(k,0) である。

[WeakSeries](WeakSeries.lean) では末尾が 200 のとき、直前の深さ 1 から始まる部分が繰り返されることを使う。例えば [Repeat.line_value](WeakSeriesCut.lean) では、M(1,1) の第 j 展開は F の後ろに R 210 を j 回並べたもので、値は a(1,1)[j] になる。

[WeakFace](WeakFace.lean) と [WeakFaceRead](WeakFaceRead.lean) は後続の列によって先頭部分の読みが変わらない条件を与える。[WeakFaceLevel](WeakFaceLevel.lean) は 200 の追加を、[WeakFaceBuild](WeakFaceBuild.lean) は 210 の追加を扱う。[WeakFaceStandard](WeakFaceStandard.lean) と [WeakFaceOrigin](WeakFaceOrigin.lean) で必要な標準性を証明する。

## 途中の上端 C

[Quad.run_iff](WeakQuadCut.lean) は、区間用の逆写像が M を返すことと、
M が C 以下の標準行列で入力項を ytosk の Val で表すことの同値を示す。
上端 C の値は v。0 と v も含む。

- Quad.rank_val は、この区間で入力項の Term.val と出力行列の bmsAllL 2 による階数が等しいことを示す。
- Quad.locate_iff_rank は SRO から始める接頭辞探索にも適用できる。入力項が v 以下か、候補行列 M が C 以下なら、M の列数から決めた回数で M を返すことと階数の一致が同値になる。
- Quad.line_value は全ての自然数 n について C[n+1] の値が v[n] に等しいことを示す。C[0] は空行列。

## 展開と基本列を対応させる方法

[WeakRoot](WeakRoot.lean) と [WeakGraft](WeakGraft.lean) では、根が一つの行列 P で、
根の子の寄与を足した項 Snoc.arg P と、正規化後の psi_0 の引数 b を区別する。
中間項については [WeakForm](WeakForm.lean) の Form を使う。
[WeakNormalize](WeakNormalize.lean) で、任意の項 x に対して Form (sf x) と sf (sf x) = sf x を証明した。
最終的な値の標準性は isOT で確認する。

1. [WeakQuad](WeakQuad.lean) で P R の第 n 展開が P 110 の後ろに 221 320 を n 回並べた行列になることを示す。各展開の値を基本列と比較して、P R の値が psi_0(b + psi_1(t)) となる条件を証明する。
2. [WeakQuadTail](WeakQuadTail.lean) では、P R の末尾に行列 D の各列の先頭を 2 増やしたものを付ける。D の値を x とすると、条件を満たす場合の値は f_b(x) = psi_0(b + psi_1(t + x)) となる。[WeakQuadBuild](WeakQuadBuild.lean) の Tail.build には、付けた行列の標準性、項の大小条件、P と D の証明が必要になる。
3. [WeakQuadEnd](WeakQuadEnd.lean) で P R 210 の第 n 展開の値が 0 に f_b を n 回適用した項になることを示す。第 n+1 展開を作るには、前の段階の行列を手順 2 の D に使う。P = F では b = t となり、全ての条件を証明できる。

## 全域で残っていること

[Forest.Complete](Forest.lean) は、全ての可算な標準項を対象とする逆写像の存在、全射性、階数保存をまとめた命題である。まだ全域では証明していない。

[WeakInsertRank](WeakInsertRank.lean) は、階数 eps(a) の行列の後ろに 110 と上記の方法でずらした D を付けたとき、定理の標準性と形の条件の下で、階数が eps(a + w^rank(D)) になることを示す。eps はイプシロン数の列挙関数である。
[WeakZeta](WeakZeta.lean) はこれを反復し、110 210 の追加によって、直前の階数を超える最小の eps の不動点が得られる条件を示す。
Cap.zeta_iff により、より小さい行列の証明を仮定してよいなら、F より大きく階数が eps の不動点の極限である場合に絞れる。

[WeakBlocks](WeakBlocks.lean) と [WeakQuadStandard](WeakQuadStandard.lean) は、同じ全域の目標を行列の形で絞る。
Quad.bounds_iff で残るのは、より小さい行列が全て証明済みで、Blocks.Pending Quad.rule を満たす行列 M について、次を示すことである。

    isOT (evaluate M) = true
    任意の k に対し、ある n >= k+2 が存在して
    (evaluate M)[k] <= evaluate (M[n]) < evaluate M

右辺の条件は [Remaining.At](Remaining.lean) である。展開の番号が一致することは要求しない。


[WeakHigher](WeakHigher.lean) と [WeakFaceCut](WeakFaceCut.lean) により、全ての k, n の結果を同時に使える。Stairs.bounds_iff では上の条件を調べる対象を Stairs.PendingAll に絞った。これは R 210^k 200^n のどの組についても Blocks.Pending を満たすことをいう。Stairs.complete_above によれば、より小さい行列が全て証明済みのとき、さらに D より大きいものだけに対して、評価が標準項になることと階数の一致を示せば全域の証明が完成する。
