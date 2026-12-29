[← Back](../README.md) | [Chinese (Simplified)](Vault-zh-Hans.md) | [Chinese (Traditional)](Vault-zh-Hant.md) | [English](Vault.md) | [Japanese](Vault-ja.md) | [Korean](Vault-ko.md)

# Q 220 320 までの階数保存と全域で残る条件

[前の区間](Crown-ja.md) | [階数と逆変換](VaultRiseCut.lean) | [全域で残る条件](VaultIsolate.lean)

3 桁で 1 列を表す。行列の順序は標準行列の辞書順とする。

    Q = 000 111 210 210 110 221 320 300 411 510 510
    w = omega
    W_i = psi_i(0)
    U(x) = psi_w(x)
    A = U(W_w + W_1)
    C = psi_0(A)
    B = U(W_w + C)
    V(x) = psi_0(A + psi_1(B + x))

| 行列 | ytosk の評価値 |
|---|---|
| Q 210 321 310 420 530 （前回） | V(psi_1(W_w + psi_1(W_3))) |
| Q 220 | V(W_2) |
| Q 220 310 300 | V(psi_2(W_1 + 1)) |
| Q 220 310 410 | V(psi_2(psi_1(W_1))) |
| Q 220 310 420 530 | V(psi_2(psi_1(W_3))) |
| Q 220 310 421 | V(psi_2(psi_1(W_w))) |
| Q 220 310 421 520 500 611 710 710 | V(psi_2(psi_1(B))) |
| Q 220 310 421 520 500 611 710 710 420 | V(psi_2(psi_1(B + W_2))) |
| Q 220 320 | V(psi_2(W_2)) |

最後の行以下の**全標準行列**で階数が一致する。[VaultRiseCut](VaultRiseCut.lean) の名前空間は Ytosk.Inverse.Vault.Replay.Rise。

- rank_all は階数保存、onto は接頭辞探索で全行列が得られること、exact は SRO からの探索が正しい階数の行列を返すことを示す。
- locate_iff_rank は接頭辞探索の成功と階数の一致を結ぶ。cofinal は区間内での共終性を与える。
- Index.Strip.rise_partition は [First](OmegaPartition-ja.md) の下端を今回の上端まで引き上げる。

## 全ての高さで成り立つこと

    R = 110 221 320 300 411 510 510 220 320
    D(k) = SRO[k+1] に R を付けたもの
    t(0) = 1
    t(i+1) = W_(t(i))

[eval と unbounded_both](VaultRise.lean) により、D(k) の値は V(W_2) の外側の A を t(k+2) に替えたものであり、D(k) とその値はそれぞれの全域で共終になる。任意の行列と項を同時に超える k がある。

[exact_start と exact_all](VaultMatch.lean) で、M が Q 220 320 または任意の D(k) なら次を証明した。

    evaluate(M[i]) = evaluate(M)[n]  <=>  i = n+1

展開後のコピーを読むと、J(x) = psi_1(B + psi_2(x)) の反復になる。[advance](VaultAdvance.lean) はコピー内にさらに同型の構造がある場合も扱う。

D(k) までの階数保存には、SRO[k+1] 未満での階数保存があれば十分である。これが [no_first_failure](VaultRise.lean) である。共終な点列での評価式だけから、点と点の間の全行列の階数保存はまだ導けていない。

## 高さ 0 で 211 の列をまとめて読む

P は 000 111 から始め、211 と行列を組にして任意の有限回続ける。各行列は第 1 成分を 3 だけ増やして置く。各行列とその値 x のリスト L は Groups.Placed 0 L を満たし、評価対象の全体は標準行列とする。

    s = w^(1 + w^x_1 + ... + w^x_r)
    H(x) = psi_0(psi_s(x))

| 行列 M | 評価値 | evaluate(M[i]) = evaluate(M)[n] の必要十分条件 |
|---|---|---|
| [P 200](VaultLast.lean) | H(1) | i = n |
| [P 210](VaultTagCopies.lean) | H(W_1) | i = n+1 |

200 は 111 からの部分を横に並べる。[argument](VaultTape.lean) は各組のリストが異なる場合も根の引数を W_s の和として読む。210 は P を深さ 2 ずつずらして重ねる。[insert](VaultTagLift.lean) により 1 枚ごとに H を適用する。

## 任意の高さで 211 の組を読み飛ばした後

P を SRO[k] に 111 と上の組の列を付けた行列に替える。L は Groups.Placed k L を満たすとし、各行で評価する行列は標準とする。s は上と同じである。

    H = W_(W_(...W_s...))   （W を k+1 回適用）
    b = 0  （k = 0）、H  （k > 0）
    F(x) = psi_0(b + psi_s(x))

| 行列 M | 評価値 | evaluate(M[i]) = evaluate(M)[n] |
|---|---|---|
| [P 111](VaultSlopeGap.lean) | psi_0(H + W_w) | 全ての i, n で不成立 |
| [P 200](VaultHighExact.lean) | F(1) | k = 0 なら i = n、k > 0 なら i = n+1 のときに限る |
| [P 210](VaultHighDiag.lean) | F(W_1) | k = 0 なら i = n+1 のときに限る。k > 0 では全ての i, n で不成立 |

一致しなくても共終性を証明できる。t = evaluate(M) として、全ての n で次が成り立つ。

    P 111          t[n+1] < evaluate(M[n+2]) < t[n+2]
    P 210, k > 0   t[n]   < evaluate(M[n+2]) < t[n+1]

[111 の評価](VaultSlopeCap.lean) と [210 の反復](VaultOrbit.lean) から従う。後者では M[n+1] の値が psi_0(H) に F を n 回施したものとなる。

## 200 以下の行列を取り出す

第 1 成分だけに 2 を加える操作を lift とする。D = P ++ lift(M) が標準で、M が 000 で始まるとする。P 200 と P 210 も標準とする。

- [Diag.earlier](VaultProjection.lean) により M は標準で、ある n で rank(M) <= rank((P 210)[n+1]) < rank(D) となる。
- D より小さな行列が全て認証済みなら、x = evaluate(M) に対して [x < F(x)](VaultOrbit.lean) が従う。[insert](VaultForestRow.lean) により evaluate(D) = F(x) となる。M の根の個数は任意である。
- M が 2 列以上のとき、末尾が 000 なら [evaluate(D[i]) = evaluate(D)[i]](VaultForestSucc.lean)、それ以外なら [evaluate(D[i]) = F(evaluate(M[i]))](VaultForestLimit.lean) が全ての i > 0 で成り立つ。後者では M の共終性を使う。

[VaultEmbed](VaultEmbed.lean) はもっと一般の対角展開を扱う。E = A ++ [(d+1,1,0)] が標準で、最後の列の第 2 成分の親が先頭なら、空行列または 000 で始まる M について次が成り立つ。

    A ++ liftBy(d+1, M) が標準  <=>  M が標準かつ M < E

この写像は E 未満で順序を保存し、M の階数を真に大きくし、像を E 未満に保つ。M の末尾が 000 でない極限の場合、全ての展開と可換である。ここまでは翻訳写像に関する仮定を使わない。

## 途中にある 111 から読み直す

A は任意の空でない単根の接頭辞とし、B は 111 と 211 の組の列を合わせた部分とする。A の末尾の列が B の先頭の添字を参照すると、A の評価も変わる。このときも [Side.initial_eq](VaultJointEq.lean) により、参照先の添字 s を固定すれば、それより前の列から根への寄与 b は一定となる。F(x) = psi_0(b + psi_s(x)) と置く。

最初の不一致の候補について、[Free.test](VaultFreeTest.lean)、[Free.Cap.test](VaultFreeCut.lean)、[Joint.test](VaultJointTest.lean) は A、B の形に加え、各組の行列が元の行列より小さい標準行列であることや、必要な項の標準性などを判定する。これらの前提が成り立つ場合、次の行列を候補から外せる。

- A B lift(M) で M が空でない場合。値は F(evaluate(M))。[Free.bounds](VaultFreeSteps.lean) と [Joint.bounds](VaultJointSteps.lean) は M の基本列から共終性を導く。M が複数の根を持ってもよい。
- D = A B 210 の場合。値は F(W_1)。A から B の先頭への参照がなければ [evaluate(D[i+1]) = evaluate(D)[i]](VaultFreeSeries.lean)。参照がある場合は [evaluate(D)[i] < evaluate(D[i+2]) < evaluate(D)[i+1]](VaultJointSeries.lean)。

[VaultChecks](VaultChecks.lean) で、A が 000 111 211 200 の場合と 000 111 211 210 の場合を検査した。いずれも冒頭の連続区間の外にある。検査は上の一般定理を使う条件の確認であり、これらを含む区間全体の階数保存は未証明である。

## 第 2 成分が正、第 3 成分が 0 の末尾を展開するとき

ここでは標準行列 M の第 1 成分が先頭以外で正とする。列番号は 0 から数える。末尾 p の第 2 成分の親を r とする。

### コピー元が先頭の場合

M = P (d+1,1,0) で r = 0 とする。F(x) は P (d+1,0,0) の末尾の o 値を x に固定して先頭を評価する [applyAt](VaultSocketRun.lean) である。[代入](VaultSocketTree.lean) は任意の空でない単根の標準行列 B について、P の後ろに第 1 成分を d+1 だけ上げた B を付けた行列が標準なら、その評価が F(evaluate(B)) になることを示す。

    evaluate(M)      = F(W_1)
    evaluate(M[n+1]) = F^n(evaluate(P))

[展開前](VaultSocketLimit.lean) と [展開後](VaultSocketOrbit.lean) の式に階数保存の仮定はない。[Path.found](VaultSocketTest.lean) が真なら、さらに全ての n で次が成り立つ。

    evaluate(M)[n] <= evaluate(M[n+2]) < evaluate(M)

判定は、末尾から根に向かって変化する子の寄与と、[正規化の条件](VaultSocketFrame.lean) を調べる。これらの条件が [初項から先の全反復に使えること](VaultSocketRead.lean) を証明した。

### コピー元が任意の列の場合

[Case.orbit](VaultPivotRead.lean) は r が 0 でも正でも使える。M の末尾の o 値を x に固定したときの第 i 列の値を F_i(x) とする。s は M[2] の第 r 列の o 値である。

    o(M[n+2],r)      = F_r^n(s)
    evaluate(M[n+3]) = F_0(F_r^n(s))

[依存関係の順序](VaultPivotOrder.lean) で、末尾に依存しない計算と、後続のコピー内の計算を先に済ませられる。[その二つの部分の方程式](VaultPivotSplice.lean) から、コピー数を一つ増やしたときの第 p 列の値が元の第 r 列の値と一致する。この反復式にも階数保存や項の標準性の仮定はない。

[Trace.found](VaultPivotTest.lean) が真なら、対角化する位置と初項の検査を使い、[全ての n に対して](VaultPivotCover.lean) 次が従う。

    evaluate(M)[n] <= evaluate(M[n+3]) < evaluate(M)

この判定は、値の変化が子から親へ伝わり、途中の添字が変わらない場合を扱う。判定が偽でも、共終性が破れるとは限らない。

[正規化で反復の位置が一つ進む場合](VaultPivotAdvance.lean) も列ごとに数える。[具体例](VaultPivotExamples.lean) はコピー元が先頭以外の場合を含む。

## 末尾が (d,0,0) で d が正の場合

末尾の行 0 の親を r とし、末尾の位置を r+L とする。M[n] では長さ L のブロックが横に n 回並ぶ。以下では n >= 2 とする。

- [各コピーの根の値](VaultFlatValues.lean) は最後の一つを除いて共通の項 u である。最後だけは元の行列の末尾を除いて計算した値 v になる。
- 元の r が親の和に入るとき、[2 個目以降](VaultFlatCount.lean) は全て和に入る。最初のコピーが上げ先で、末尾を除くと topped になる場合だけ最初を数えない。数える個数 k はこの場合 n-1、それ以外は n。
- これらの式は標準行列で、元の評価が [Good3](VaultFlat.lean) を満たす場合に使える。下記の判定はこの条件も検査する。

x = evaluate(M)、y = evaluate(M[n]) とする。

| 判定が真となる場合 | 結論 | 例 |
|---|---|---|
| [Horizontal.found](VaultFlatTest.lean)、v = u | y = x[k] | [000 111 210 320 400 など](VaultFlatExamples.lean) |
| [Horizontal.Short.found](VaultShortTest.lean)、v が u より小さく [smaller](VaultShort.lean) が真 | x[k-1] <= y < x[k] | [000 111 210 300 など](VaultShortExamples.lean) |
| [Horizontal.Delay.found](VaultDelay.lean)、v = u で先頭の寄与が正規化で吸収される場合、k >= 2 | y = x[k-1] | [000 111 210 320 300 など](VaultDelayExamples.lean) |

いずれも標準で根が一つの M に対する十分条件である。最初の判定では、[正規化で引数を分割する位置](VaultFlatSplit.lean) を基本列の第 1 項で確認し、任意の正の添字へ移す。2 番目の判定では、[コピーの和](VaultShortSum.lean) に対する上界を Buchholz の関係 Lhd で強める。これで親の引数を置き換えた後も標準項になることが分かり、[根まで上下の評価を運べる](VaultShortRead.lean)。

## 第 3 行で 1 列だけをコピーする場合

M の末尾 2 列が (d,e,0) (d+1,e+1,1) なら、[M[n+2] の末尾](VaultLadder.lean) は (d+i,e+i,0) が i = 0 から n+1 まで並ぶ。最初の位置を r とし、M[2] での r の添字を V とする。

[Ladder.found](VaultLadderTest.lean) は V を無限部分 B と有限部分 k に分け、V = B+k であることと、経路上の正規化などの条件を検査する。標準で根が一つの M について、判定が真なら全ての n で次が成り立つ。

    o(M[n+2],r)      = psi_V(W_(V+n+1))
    evaluate(M[n+2]) = evaluate(M)[k+n+1]

[末尾での計算](VaultLadderTerms.lean) では、1 ずつ増える添字の途中の項が正規化で消える。[先頭側の計算](VaultLadderPrefix.lean) は 2 コピーに制限できる。両者を [Case.exact](VaultLadderRead.lean) でつなぐ。

[例](VaultLadderExamples.lean) のうち 000 111 210 321 は k = 0、000 111 210 321 320 431 は k = 1 となる。

[判定を仮定しない式](VaultLadderOrbit.lean) もある。s(v) = sf(v+1)、C(v,0) = sf(W_v)、C(v,n+1) = sf(psi_v(sumN([C(s(v),n)]))) とすれば、M[2] の最終列の出力を C(s(V),n) として先頭を再評価した値が evaluate(M[n+2]) になる。

## 第 3 行で任意の長さをコピーする場合

末尾の位置を p、行 2 の親を r、L = p-r とする。添字は 0 始まり。D は M[2] の最初の p+1 列。F_i(x) は D の末尾の o 値を x として第 i 列を再評価した値である。

- [Case.value](VaultThirdCut.lean) により、標準で単根の M について n >= 2 なら evaluate(M[n]) = F_0(o(M[n],p))。
- [Case.common](VaultThirdFixed.lean) により、M[n] の r と p の添字 V, V' は n >= 2 で一定。
- M[n] の評価が Good3 を満たせば、[Case.copied](VaultThirdCopy.lean) により x = o(M[n],p) から次の値が得られる。

      o(M[n+1],p) = shO(V,V',F_r(x))

[Case.step_iff](VaultThirdOrbit.lean) は次の Good3 を D の p より前の列の検査に帰着する。r = 0 で D の末尾が先頭の直接の子なら、[それ以外の子の寄与](VaultThirdDirect.lean) は固定される。[Root.loop](VaultThirdLoop.lean) はその和と新しい子の寄与から Good3 と値の式を同時に帰納法で示す。

| 十分条件 | n >= 0 での結論 | [例](VaultThirdExamples.lean) |
|---|---|---|
| [High.found](VaultThirdTest.lean) | x[n+1] < evaluate(M[n+2]) < x[n+2] | 000 111 210 300 111 |
| [Moving.found](VaultThirdExact.lean) | evaluate(M[n+2]) = x[n+2] | 000 111 210 210 111 |

ここで x = evaluate(M)。上の行の x は psi_0(b + W_w) で、展開後は [psi_0(b + psi_(n+1)(b))](VaultThirdHigh.lean)。下の行では、[変化する W_w が和や psi の引数の内側](VaultThirdMoving.lean) にある。

### コピー元が途中にあるとき

r が 0 であるという制限を外した。以下の判定は、標準で単根の行列について十分条件を与える。いずれも M[2] を出発点に、全ての n について M[n+2] の Good3 も同時に証明する。

- [Rising](VaultRisingRoute.lean) は V' = V+1 の場合を扱う。V の有限部分を l とする。k = l+n+1 と置くと、x[k] <= evaluate(M[n+2]) < x[k+1]。例えば [000 111 210 321 321](VaultRisingExamples.lean) では添字が w+1, w+2, ... と増える。[正規化で取り出される和の先頭部分が区間内で一定になる条件](VaultRisingSplit.lean) を使い、親でも上下の評価を保つ。
- [Stride](VaultStrideTest.lean) は r と末尾の間に他の親が入る場合も扱う。ある固定した k について全ての n で evaluate(M[n+2]) = x[k+n+2]。例えば [000 111 211 111 211](VaultStrideExamples.lean) では k = 0、000 111 211 111 210 321 421 では k = 1。

Stride の考え方は、末尾の添字 s の基本列が一定の項を加えながら進むことを使う。[Jump.next](VaultStride.lean) は s[k+1] = V' を出発点として、置換 shf(V,V',s[k+n+1]) がちょうど s[k+n+2] になる条件を与える。これを [周囲の和や psi](VaultStrideMove.lean)、[各列の評価](VaultStridePath.lean)、[行列全体の評価](VaultStrideRoute.lean) の順に持ち上げる。

### 末尾のコピーとその親で添字が変わる場合

- 行 0 で、最後のコピーの出力 X が途中のコピーより小さい場合を [Layers](VaultLayersTest.lean) で扱う。i は最初のコピーが和に入らないなら m-1、入るなら m。m >= 4 で、判定に使った d について k = i-2+d とおくと、x[k] <= evaluate(M[m]) < x[k+1]。判定は d = 1 と d = 0 を試す。[先頭のコピーが正規化で消える場合](VaultLayersFirst.lean) と [最後のコピーの影響が複数の親に及ぶ場合](VaultLayersPass.lean) を含む。
- 行 0 でコピー元が添字の計算に使われる葉なら、[Bumps](VaultBumpTest.lean) の条件の下で m >= 2 のとき evaluate(M[m]) = x[m+1]。例えば [000 111 211 300 111 211 300](VaultBumpExamples.lean) では親の添字が w^(m+1) となる。[コピー 1 個あたりの寄与](VaultBumpCopy.lean) は、親の指数には 1、親の和には 0 である。
- 行 1 では、[Raised](VaultPowerTest.lean) が [000 111 211 310 110 221 321 420](VaultLayersExamples.lean) のような例に使える。コピーで動く値 X が w^X = X を満たすことを [全反復について示し](VaultPower.lean)、[途中の列の添字にも X を代入する](VaultPowerPlug.lean)。[Orbit.series](VaultPowerOrbit.lean) では反復の番号を n*(k+1)+i とする一般の形で共終性を証明した。
- 行 2 の Rising では、最初のコピーの引数 c と固定部分 b に c <= b を許す。[000 111 210 321 410 321](VaultLayersExamples.lean) は c < b の例である。

## 3 種類の展開を固定した行列で読む

[Recurrence.formula](VaultRecurrence.lean) では、M を標準で単根、末尾が 000 と 100 以外とする。n は任意の自然数である。Good3 や階数保存の仮定はない。

    sequence(M,n) = evaluate(M[n+3])

sequence の計算に使う行列は M と、たかだか 3 回分のコピーから作る行列だけである。n で変わるのは、和に入れる回数や項の反復回数である。

- 行 0 の展開は [Weighted.Case.formula](VaultWeightedFormula.lean)。M[3] で中央のコピーの根を、親の子の一覧で n+1 回読む。添字の計算が同じ一覧を参照するときも同様にする。[子の対応](VaultWeightedKids.lean) と [上げの対応](VaultWeightedLink.lean) を合わせて [評価方程式](VaultWeighted.lean) に適用する。先頭のコピーが和に入らないことも [考慮している](VaultWeightedRoot.lean)。
- 行 1 の展開は上記の [Pivot.Case.orbit](VaultPivotRead.lean)。
- 行 2 の展開では、添字を変数 v のまま残す。[Block.formula](VaultThirdUnconditional.lean) では次の式を使う。

      G(0,v)   = finishAt(v)
      G(i+1,v) = combine(v,G(i,next(v)))
      sequence(M,n) = F_0(G(n+1,V'))

  finishAt は M[1] で r の添字を v として求めた r の出力。next は M[2] で r の添字を v として求めた p の添字。combine(v,y) は M[2] でさらに p の出力を y として求めた r の出力である。[next は y に依存しない](VaultThirdBoundary.lean)。[コピーを一つ除いたときの方程式](VaultThirdBlock.lean) と [コピーより前の添字の一致](VaultThirdGlue.lean) を使う。

## 全域の主張と同値な上限の条件

[Recurrence.complete_iff_layers](VaultLayersCases.lean) で、全域の主張は次の条件と同値になる。M は標準で単根、長さ 2 以上、100 を含まず、outsideLayers が真のものに限る。

> evaluate(M) は標準項で、任意の標準項 y に対して次が成り立つ。
>
>     y < evaluate(M)  <=>  ある n で y < sequence(M,n)

最初の不一致を考えるとき、これより小さい全行列の正しさから、sequence(M,n) の各項が標準で狭義単調増加することまで従う。残る問題は、その列の上限が元の評価値に等しいかどうかである。


[Rise.complete_iff_outsideLayers](VaultLayersCases.lean) は [Complete](Forest.lean) と次の命題の同値を示す。

> outsideLayers M が真の任意の M と自然数 n に対し、j >= n+2 が存在し、evaluate(M) が標準項で、evaluate(M)[n] <= evaluate(M[j]) < evaluate(M) となる。

[判定](VaultCheck.lean) は M, n, j を与えると計算できる。全ての n に対する j の存在は未証明である。

最初の不一致があると仮定すると、[候補の形](VaultCases.lean) と [接頭辞の制限](VaultGuard.lean) が従う。[rest](VaultTail.lean) は SRO[k] と、その直後に 111 があればその列および 211 の組を読み飛ばした残りである。この残りが R より大きく、[2 列以上](VaultWide.lean) の場合だけが残る。[back](VaultReturn.lean) により、残りが 200 で始まる場合はその後で第 1 成分が 1 に戻る。

## 有限の列挙と最初の不一致

[Sweep.list](VaultSweep.lean) は長さ n 以下の標準・単根・100 なしの行列を接頭辞から列挙する。[mem_iff](VaultSweepExact.lean) で漏れがないことを証明した。[remain](VaultSweepCases.lean) は候補の形と既知の十分条件を使って絞ったリストである。

長さ 8 以下の remain の実行結果は次の 1 件だった。

    000 111 211 300 210 111 211 300

[Carrier](VaultCarrier.lean) は列 5 の添字の変化が上げを通じて列 4 に伝わる形を扱う。この例では M[n] の列 5 と列 4 の添字がともに w^(n+1) になる。添字を実際に使う列がコピー元の親と異なってもよい。[refined](VaultSweepRefined.lean) では [この場合](VaultCarrierTest.lean) も除く。長さ 8 までという数値は列挙の実行結果である。

[obstruction_iff](VaultObstruction.lean) は全域での失敗と、次のいずれかが起きる候補の存在が同値であることを示す。候補では、それより小さい標準行列が全て正しく、sequence(M,n) の各項が標準で狭義単調増加する。

1. evaluate(M) が標準項でない。
2. ある n で evaluate(M) <= sequence(M,n)。
3. ある標準項 y < evaluate(M) について、全ての n で sequence(M,n) < y。

## 行 0 と行 1 の比較条件の解消

p は末尾の列番号、r はコピー元、o(i) は列 i の出力、v(i) はその添字。Good3 は全列の o と v が標準項で、各親が和に数える子の出力が左から広義単調減少することをいう。

[Truncation.erase](VaultTruncateApply.lean) は標準行列 M から最後の 1 列を削った行列 T を扱う。M が Good3 で、T の全列の o が標準項なら、T も Good3 で、残る各列 i について

    o_T(i) <= o_M(i)    v_T(i) <= v_M(i)

が成り立つ。[添字の計算](VaultTruncateSub.lean) と [出力の計算](VaultTruncate.lean) を呼び出しの順に同時帰納法で証明した。T で数える子は M で数える子の先頭部分で、T で最後に数える子より前の出力は一致する。最後の子の添字が変わるときは、その子の T での引数は 0 になる。

x = evaluate(M) と置く。[両行の sandwich](VaultLowerRows.lean) は、標準・単根の M が Good3 で、T の出力が全て標準項のとき、次を与える。

- 行 0 では r > 0 かつ M[k+3] が Good3 なら x[k+1] <= evaluate(M[k+3]) <= x。途中のコピーと最後のコピーを比較して [親の出力](VaultLocalCounted.lean) の上界を得る。添字に影響する場合は [親](VaultLocalParent.lean) と [祖父](VaultLocalGrand.lean) に分け、[末尾を削ったときの和](VaultLocalDrop.lean) に帰着する。
- 行 1 では 0 <= m <= k で M[m+3] の全列の出力が標準項なら x[k] <= evaluate(M[k+3]) <= x。[最初の比較](VaultTruncateApply.lean) から [上界](VaultLocalCap.lean) を維持する。[コピー元での対角反復](VaultLocalDiagonal.lean) が下界を与える。

右端の等号は許している。最初の不一致では展開先の値が狭義単調増加するため、さらに先の展開の上界を使って狭義にできる。[obstruction_misses](VaultLocalTest.lean) がこの議論である。

## 全域に十分な二つの命題

[complete_of_good](VaultIsolate.lean) では以下の二つで全域の階数保存と逆変換が従う。

1. 全ての標準行列が Good3 を満たす。
2. refined に残る行 2 の候補 M について、任意に大きい n で、ある s >= 0 が存在して次を満たす。

       X = o_M(r)
       fsD(X,natT(n+1)) <= o_{M[s+n+3]}(r) <= X

fsD は対角化に使う項を指定する基本列の演算である。[コピー元の引数が極限であること](VaultUpperRow.lean) と、[r より左で評価に関わる列](VaultLocalCut.lean) を使い、[この上下界を根まで運ぶ](VaultLocalPropagate.lean)。[complete_of_regular](VaultIsolate.lean) では 1 の仮定を候補とその展開先などに限定できる。二つは十分条件であり、両方とも全域では未証明である。

## 行 2 で末尾の親によって分ける

以下では候補 M と全ての M[n+1] が Good3 を満たすと仮定する。p = r+L が末尾で、行 2 の親が r、行 0 の親が q である。V = v_M(r)、X = o_M(r) と置く。

- q = r で、末尾への上げがない。[CountedRoot.bounds](VaultCountedBounds.lean) は全ての k で fsD(X,natT(k)) < o_{M[k+2]}(r) < X を示す。[最後の子を削る不等式](VaultBeforeLast.lean) と [初期値の評価](VaultCountedSeed.lean) の後、[反復式](VaultCountedForm.lean) に [上界](VaultFixedLimit.lean) を適用する。
- q = r で、p-1 から p へ上げる。[Upgrade.orbit と bound](VaultUpgradeBounds.lean) により、M[1] の r の引数に sh(V,V+1) を m 回適用すると M[m+1] の引数になる。k <= m+1 なら fsD(X,natT(k)) <= o_{M[m+1]}(r) <= X が成り立つ。
- q != r なら、行 0 で q の親は r、p は q の bump である。q を r の和に数え、q より前までの引数 B が sh(V,S) で不変なら、[Middle.bounds](VaultMiddleBounds.lean) が最初と同じ狭義の上下界を与える。S は M[2] の q の添字である。

[Thin.Basic と Thin.Context](VaultThin.lean) は行列の構造、評価の整合性、Good3、評価順と 1 列削除の不等式だけを使う。[replay](VaultReplayProof.lean) は Ytosk の既存の証明項と命題の定数を置換し、その都度カーネルで新しい定理として検査する。元の強い仮定のうち、この形で使えない箇所には [別の証明](VaultThinMiddle.lean) を用意した。

[complete_of_gaps](VaultNarrowRoot.lean) では行 2 の比較条件を [Gate.Missing](VaultGate.lean) に限定した。残るのは q != r で、次のどちらかである。

1. q-1 から q に上げ、r の和に q を数えない。
2. q を数えるが B が不変でなく、UpgSibV も成立せず、q より前に数えない子 d で v_M(d) <= S となるものがある。

これは反例があるなら満たす必要のある条件である。この条件を満たす行列が実際に反例になるとは限らない。

## q != r での共通の漸化式

q を数えるかどうかによらず、M と M[n] (n >= 2) が Good3 を満たすとする。G は q の bump の寄与を末尾 p を除いて 1 に加えた和、S = V + w^G とする。X_n は M[n] の r の出力の引数とする。

    o_{M[n]}(r) = psi_V(X_n)
    X_(n+1) = sh(V,S,X_n)
    o_{M[k+2]}(r) = psi_V(sh(V,S)^k(X_2))

[展開後の親と子](VaultIndirectLayout.lean) を調べると、M[n] で r が最後に数える子は q、q が数える子は p だけになる。[添字の計算](VaultIndirectLevels.lean) で r の添字は V、q と p の添字はともに S になる。r が q より前に数える子の出力は n に依存しない。

その子たちだけで作った引数を B とする。[X_n は B より大きく、全ての加数が psi_S(0) 以上](VaultIndirectFrame.lean) である。よって sh(V,S,X_n) の加数は全て psi_(S+1)(0) 以上になる。そのため q と r の両方で正規化した結果が sh(V,S,X_n) そのものになる。[Indirect.orbit](VaultIndirectOrbit.lean) がこの漸化式を任意の k に適用した定理である。

### 有限個の項で全ての k を比較する

[Indirect.test](VaultIndirectTest.lean) は o_M(r) の引数と X_2 を対にして [右端をたどる](VaultIndirectRoute.lean)。

- 和なら、先頭の加数が一致し、sh(V,S) で不変であることを確かめて、残りを比較する。
- psi_a の引数に入るときは、添字 a が一致し、V < a かつ shf(V,S,a) = a を確かめる。
- 元の項が psi_U(0)、U = V + w^(G+1) なら、相手の先頭の添字 t が標準項で V < t < U であればよい。
- 元の項が psi_A(0) で、相手の先頭の添字 D が標準項で V < lev(D) なら、A と D の内部を同じ規則で比較できる。この範囲では shf と sh が一致し、反復しても範囲を出ない。[例](VaultIndirectExamples.lean) の 000 111 211 310 111 211 では、この規則で添字を 1 段降りる。

この判定が通ると [Route.bounds](VaultIndirectSandwich.lean) から全ての k で

    fsD(o_M(r),natT(k)) < o_{M[k+2]}(r) < o_M(r)

が従う。[complete_of_finite_tests](VaultRouteGap.lean) は標準行列全体の Good3 と、残った行列でのこの判定の成功を全域に対する十分条件とする。各行列での判定は有限だが、行列の長さに上限はない。判定の失敗だけでは反例にならない。

## Good3 の帰納法で見る位置

[Sound](VaultExtensionSound.lean) は Good3 と FrameOT の組である。FrameOT は、子を左から和に入れる途中の各段階でも親の項が標準形になるという条件である。これは Good3 を強めた仮定である。

M の末尾の列番号を p、T = M.take p とする。T が Sound で、M の中で初めて問題が起きる親を i とする。「初めて」は [評価に使う呼び出しの順](VaultExtensionSound.lean) で測る。i の添字と、i が数える子の値は既に標準項である。

- [Data.agree](VaultExtension.lean) により、末尾追加の影響を受けない計算は T と M で同じである。ここで M の Good3 は不要である。
- [新しい末尾 p](VaultReadyLeaf.lean) 自体を数える場合、p が親の標準形を壊すことはなく、[それより前のどの兄弟の出力も超えない](VaultReadySibling.lean)。
- i が数える子 j で検査が必要になり得るものは [Candidate](VaultExtensionEdges.lean) の二種類に限る。いずれも j < p である。
  1. T では数えず、M で新しく数える j。これは p の行 0 の親で、i が最後に数える子である。
  2. T でも数え、値が変化した j。M で j より後に数える子は高々 1 個である。

[Probe](VaultReady.lean) は次の二つを調べる。

1. j の左隣に数える子 a があれば o_M(j) <= o_M(a)。既存の子では [値が増えたとき](VaultExtensionPair.lean) だけでよい。
2. v_M(i) < v_M(j) のときの [成分の上界](VaultExtensionSafe.lean)。j の出力を psi_s(y)、j を取り込んだ直後の親の引数を D とする。親の添字の段で見た y の全成分が D 以下であり、D != y のときは s の全成分も D 以下であることをいう。

[all_sound](VaultReadyScan.lean) は全ての標準行列での Sound と、この帰納法の局所条件 Scan が同値であることを示す。[complete_of_scan](VaultReadyScan.lean) は Scan と、RootGap に残る行列に対する Indirect.test の成功を仮定して全域の結論を与える。どちらの仮定も全域での証明は残っている。

## 末尾を追加したときの成分の追跡

[Review](VaultWalkReview.lean) では、親 i より前に計算された親については、子の出力の順序も帰納法の仮定に入れる。さらに、正規化で添字 s が消える D = y の場合にも、s の成分が D 以下であることを要求する。これを加えた性質を [Valid](VaultWalkBound.lean) とした。review_iff が示す同値は全標準行列での Valid と Review の間のものである。

### 新しく和に入る列

列 j の添字が j-1 からの上げの対象であるとする。j を数えるとき、直前に数える兄弟を d とする。

1. [previous](VaultWalkPath.lean) は d の存在と、o(d) の計算から v(j) の計算まで最後の寄与をたどる経路の存在を示す。直前の兄弟を数えないときは、その兄弟の添字を使う一つ前の部分木まで戻る。途中で飛ばす兄弟の個数には上限がない。
2. [guard](VaultWalkGuard.lean) は行 1 の祖先関係を、[through_bump](VaultWalkBump.lean) は添字に使う最後の孫の成分を保つ。[carry](VaultWalkCarry.lean) により、親 i から見える v(j) の成分は、d の出力の引数に入っているか、引数が 0 で添字に入っている。
3. [stored](VaultWalkStored.lean) は、それらの成分が j を取り込む前の親の引数 B に全て含まれることを示す。ここで必要な順序条件は左側の子たちと計算済みの親に対するものだけである。

T で数えず M で初めて数える j < p は、[この上げの対象で、j が数える子は空か p だけ](VaultWalkFresh.lean) である。[j の引数の成分は 0 に限られる](VaultWalkZero.lean)。したがって B の時点で親が標準形であれば、[fresh_bound](VaultWalkRisk.lean) によって j の両方の成分条件が成り立つ。**兄弟との順序比較は別に必要**である。

### 前から数える列

[grow](VaultWalkGrowth.lean) は、i の出力より先に呼んだ添字と出力が、末尾の追加で小さくならないことを示す。M 全体の Good3 は使わない。[添字の比較](VaultWalkSub.lean) と [最後に数える子の比較](VaultWalkMove.lean) の同時帰納法である。

[Risk](VaultWalkRisk.lean) と [split_risk](VaultWalkSplit.lean) で、成分の不等式が初めて破れるなら、T で数えていた j の出力が狭義に増え、次のどちらかが起きることが分かる。a = v_M(i)、s = v_M(j)、o_M(j) = psi_s(y)、D は j を入れた直後の引数で、a < s とする。

- **添字の増加**。T で j は topped、つまり子がないか最後の子が bump である。s が増え、j-1 から j への上げはなく、j の行 2 が非零か j 自身が別の列に上げられる。D を超える成分は s にある。[このときの引数](VaultWalkTop.lean) の成分は 1 以下か s の成分である。
- **添字は不変**。T で j は topped ではない。D を超える成分は y の中で段 a から見えるが、段 s からは見えない。s の成分でも、T での j の引数の成分でもない。[advance](VaultWalkBound.lean) の比較により古い成分は上界を保つ。

[holds](VaultWalkList.lean) と [complete_of_review](VaultWalkReview.lean) を合わせると、全域で残る十分条件は、兄弟の比較 Pairs、上の二つの失敗を排除する Clear、行 2 の RootGap に対する Indirect.test の成功である。いずれも全域での証明は残っている。

### 全標準行列での必要十分条件

[good_iff](VaultWalkRecover.lean) で、全標準行列での Good3 と Review の同値を証明した。

- [retained](VaultWalkRetained.lean) により、変わった添字の成分が上界を破ると仮定すると、正規化でその添字は消えない。[regular](VaultWalkRegular.lean) では全域での Sound と Review が同値になる。
- [recover](VaultWalkRecover.lean) では、j を入れる直前の親の標準性を復元する。j を前から数えていた場合は T で同じ和を使う。新たに数える場合は j が最後の子である。直前の和 B が空でなければ y < o(j) <= B が成立し、書き換えが起きず、B は最終引数の先頭部分になる。全域での Good3 を仮定して長さの帰納法で全域での Sound を得る。

### 兄弟の添字と出力

[Twins](VaultWalkAnchor.lean) は、行 0 の親が同じで連続する二つの子が同じ列をもち、行 1 が親より大きく、行 2 が 1 のときに、右の添字が左以下になるという条件である。和に数えない子も含めて比較する。全標準行列での Twins を Matching と呼ぶ。**Matching 自体は未証明**である。

- [different](VaultWalkColumns.lean) は、数える子の列が異なり、右の子 j が j+1 を参照する場合を除くと、右の添字が左の添字より小さいことを示す。ここに Twins は要らない。
- [next_le](VaultWalkForward.lean) は j+1 の一つ前の兄弟を使い、Twins から j+1 への参照も扱う。[subs](VaultWalkTwins.lean) は数える子の添字が非増加であることを導く。新しく数える子では [fresh_pair](VaultWalkTie.lean) により、添字が等しくても出力の順序が保たれる。
- このため [Ties](VaultWalkPairs.lean) が調べるのは、前から数える右の子の出力が増加し、列も添字も等しく、右の子が空でない和を持つ場合の引数の比較だけである。
- [complete_of_twins](VaultWalkReduce.lean) は、Matching、局所的な Ties と Clear、HiddenTest から全域の結論を与える。Good3 の下で Twins から UpgSibV を得るので、行 2 の RootGap のうち q を数える場合は消える。HiddenTest は q を数えない場合の Indirect.test の成功をいう。

### 添字側で上界を破るときの帰結

以下では Twins を仮定する。親 i が j を数え、a = v(i) < s = v(j) とする。

1. [narrow](VaultWalkNarrow.lean) は、行 1 が親より大きく行 2 が 1 の列の添字について、その先頭の段が親の添字以下か、それを超える場合は W_t の形で親より高い段から見える成分は 0 だけだと示す。[低い孫](VaultWalkLow.lean) の添字は親の添字以下であり、[高い孫](VaultWalkHigh.lean) は最後の葉になる。高い項があれば [それ以前の低い項を吸収する](VaultWalkLevel.lean)。
2. [right と risk_row](VaultWalkRight.lean) で、j+1 に上げる場合は a から見える s の成分が 0 に限られ、InIndex の場合は j の行 1 が i より大きく行 2 が 1 になる。
3. [excess_omega](VaultWalkExcess.lean) は、冪の引数より D の全ての加数が大きいとき、冪に D 以上の成分があれば引数にも D 以上の成分があることを示す。[from_grand](VaultWalkGrand.lean) で bump の子の出力まで戻す。高い葉なら [relay](VaultWalkRelay.lean) で右の兄弟の添字に移り、計算順位を下げる。
4. [index_return](VaultWalkStrict.lean) により、InIndex で上界が破れるなら、j またはその右の兄弟 q、その bump の子 d、d の子 k があり、v(k) = a かつ psi_a(D) < o(k) となる。等号だと k の出力の標準性と矛盾する。

### 引数側も同じ比較に帰着する

[Hidden](VaultWalkHidden.lean) は、段 a では見えるが段 s からは見えない大きな成分の由来を記述する。a 以上 s 未満の添字を持ち、引数が D 以上の psi が、段 a から見える場所にあるという条件である。D の各加数が W_s 以上であることを使い、[和と正規化](VaultWalkPieces.lean)、[冪](VaultWalkPower.lean)、[評価の呼び出し](VaultWalkSources.lean) を逆にたどる。

j から下へ、行 1 が i より大きい間だけ進む。j の bump の下は別扱いにする。この範囲の [子を持つ列の添字は s 以上](VaultWalkFloor.lean) になる。従ってその列自身が上記の psi を作ることはない。右の兄弟の添字に移る場合は添字側の結果を使う。[最初に行 1 が i 以下になる列](VaultWalkExit.lean) の添字は a 以下である。そこに大きな成分が見えるには添字が a と等しくなければならない。

[trace](VaultWalkTrace.lean) と [both](VaultWalkBoth.lean) で、どちらの失敗からも次の列 k の存在が従う。

- j の下で行 1 が i 以下に初めて戻る列、または j より右の兄弟の bump の直下で戻る列である。正確な位置は [Reentry](VaultWalkBack.lean) で指定する。
- i の出力より先に計算され、v(k) = a かつ o(k) > psi_a(D) である。

[complete_of_returns](VaultWalkCriterion.lean) では、全域での十分条件を Matching、Comparisons、HiddenTest にまとめた。Comparisons は Ties と、上記の位置の k について o(k) <= psi_a(D) を要求する ReturnBound の二つである。上界を破る成分があるという仮定は ReturnBound に含めていない。この条件の必要性は示していない。

### 展開後の列を繰り返し計算せずに比較する

以下は行 2 で q が r に数えられない場合に限る。p は最後の列の位置、q は p の行 0 の親、r は p の行 2 の親であり q と異なる。添字は 0 から数える。

    P = M[2] の先頭 |M| 列
    V = v_M(r)
    G = 1 と、q の p より前の子の bumpTerm の和
    S = V + w^G
    X = M で r の出力 psi_V(X) の引数
    B = P で r が q より前の子を数え終えた時点の引数
    Y = M[2] で r の出力 psi_V(Y) の引数

[元の q の添字](VaultSeedTarget.lean) は V + w^(G+1) で、[P の q の添字](VaultSeedLower.lean) は S になる。
[Seed](VaultSeedSound.lean) は X と B の間の Route である。元の行列と同じ長さの行列だけで記述できる。

- [prefix_le](VaultSeedPrefix.lean) で M[1] の引数が B 以下であることを示した。B が 0 でなければ [pair](VaultSeedPair.lean) により Y は B のシフト以下か、B に末尾を追加した形である。前者では B のシフトを k 回と k+1 回施した値で Y の k 回のシフトを挟む。後者では末尾の追加が Route を保つ。[seed_bounds](VaultSeedSound.lean) により全標準行列での Good3 と Seed から全ての k で厳密な上下界が従う。
- [fixes](VaultSeedFixed.lean) は Good3 と Twins の下で、q に向かう参照があっても X がシフトで変化しないことを示す。
- [Fork.same](VaultSeedFork.lean) によると、M と P の同じ親が q より前で同じ子を数えるとき、親の添字とその子より前の出力列は一致する。

### どの子まで調べる必要があるか

以下では Matching と全標準行列での Good3 を仮定する。r が最後に数える子を d とする。[front](VaultSeedFront.lean) で d の存在と、d の出力から q の添字へ進む経路を得た。

- d が子を数えないとき、[follow](VaultSeedFollow.lean) と [Front.linked](VaultSeedFront.lean) で、d から q までは兄弟への参照の列になる。途中の兄弟を数える必要はない。各段は bump の下の高い葉から次の兄弟 j に進む。そこで [Link.value](VaultSeedTower.lean) により v(d) = W_(v(j)) となる。同じ形を P 側でも読み、[linked](VaultSeedLinked.lean) が段数に上限を設けず Seed を導く。
- d が子を数えるとき、[Flat](VaultSeedFlat.lean) の e を最後に数える。e の行 1 の親は r で、行 2 は 0 である。e が子を数えないなら [Flat.jump](VaultSeedJump.lean) で e+1 の兄弟に移り、そこから q までは上と同じ経路になる。[normalize](VaultSeedLow.lean) で最後の項の添字が親の添字以下のときの正規化を比較し、[terminal](VaultSeedTwo.lean) で Seed を得た。

[complete_of_deep](VaultSeedCriterion.lean) は、Matching、Comparisons と、残った場合の Seed から全域の結論を与える。残った場合は r、d、e がいずれも子を数える場合である。例は 000 111 211 210 310 111 211 で r = 0、d = 1、e = 3、q = 5 となる。

### 数える子を最後までたどる

[constant](VaultSeedLaneRoot.lean) は、最後に数える子を何段たどっても行 1 の値が d と同じ場合を扱う。さらに [Route.no_fixed](VaultSeedNoFixed.lean) で比較の間にシフトの不動点が入らないことを使い、[Tail.up](VaultSeedNormalize.lean) と [Context.resolve](VaultSeedLast.lean) で行 1 の値が途中で変わる場合も扱った。たとえば 000 111 211 210 321 420 410 111 211 では r = 0、d = 1、q = 7 で、経路 0, 1, 3, 4, 6 の行 1 は 0, 1, 1, 2, 1 となる。末端 6 の高さは d と同じなのでこの場合の Seed が従う。

[complete_of_tips](VaultSeedHigh.lean) の十分条件は Matching、Comparisons、HighTips である。HighTips が問うのは、子を数えず行 1 が d より高い末端 j について、M と P の j の添字をそれぞれ a と b とするとき psi_a(0) と psi_b(0) の間に Route があるかである。

### 末端の高さに関する仮定を外す

[complete_of_order と complete_of_comparisons](VaultSeedReduction.lean) では HighTips を仮定しない。前者は Matching と全標準行列の Good3 から、後者は Matching と Comparisons から Complete を導く。基本列の展開に対する追加の不等式は不要になった。これらはまだ条件付きの定理である。

[Context.solve](VaultSeedSolve.lean) は、列の出力を計算する呼び出しの順位で帰納する。行 1 の値が高く、数える子のない列からも、[highEnd](VaultSeedEndJump.lean) と [highBump](VaultSeedEndBump.lean) を通じて順位が真に小さい出力の呼び出しに戻れる。

- [calc_bump](VaultSeedBumpValue.lean) で最後の孫の出力 x を取り出すと、添字が s + w^(B + w^(C + x)) となる。s は行 1 の親の添字、B と C はそれぞれ外側と内側で先に足した和である。
- [parentFixed](VaultSeedBehind.lean) と [sameBumps](VaultSeedEarlier.lean) などにより、s、B、C は両側で一致しシフトで変化しない。[Route.cut](VaultSeedCut.lean) により両側の和で左の項を同じ位置まで残す。[PairOT.powerSum](VaultSeedPowerSum.lean) でべき乗後にも次の和の比較に必要な性質が残る。
- [bumpIndex](VaultSeedBumpIndex.lean) でべき乗を二度通して元の添字に戻し、[from_matching](VaultSeedAll.lean) で長さに制限のない Seed を得る。

### 兄弟の比較を全域の仮定から外す

[matching](VaultOrderMatching.lean) により、全標準行列で Good3 が成り立てば Matching が従う。[earlier](VaultOrderEarlier.lean) は展開前からある兄弟、[step](VaultOrderStep.lean) はコピーの境界を含む任意の兄弟を扱う。間接の場合の [from_matching](VaultSeedAll.lean) は元の行列に限った Twins で足りる。そこで展開による生成の帰納法でこの仮定を供給できる。[complete_of_regular](VaultOrderMatching.lean) の仮定は Good3 の全域性一つである。

### Good3 を出力の標準性と行 2 の根に分ける

[regular_iff](VaultRegularEquiv.lean) で、全標準行列の Good3 と次の二条件の連言が同値になった。

- 各列の出力が標準項である。添字の標準性はここから導ける。
- [Centres](VaultRegularCentre.lean) が成り立つ。行 2 で展開する Good3 の行列 M で末尾列の行 2 の親を r とする。n が 2 以上なら、M[n] の r で数える子の出力が広義降順で、r の出力は M の r の出力以下となる。

行 0 は [flat](VaultRegularFlat.lean) と [earlierStep](VaultRegularShort.lean)、行 1 は [pivot](VaultRegularPivot.lean) により、出力の標準性と展開元の Good3 で足りる。行 2 の古い各列では [old](VaultRegularOld.lean) が出力と添字の呼び出し順位を用い、子の降順性と値の上界を同時に示す。新しい各列は [copy2](VaultRegularCopy.lean) と [copied](VaultThirdCopy.lean) で扱える。これらをまとめた [complete](VaultRegularEquiv.lean) はまだ条件付きである。
