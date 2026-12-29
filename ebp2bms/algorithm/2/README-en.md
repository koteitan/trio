# Extended Buchholz psi <-> trio sequence, algorithm: ε₀ ≤ α < Λ

[← Back](../../../README.md) | [Japanese](README.md) | [English](README-en.md) | [α < ε₀](../1/README-en.md) | [ε₀ ≤ α < Λ](README-en.md)

For $`\varepsilon_0\le\alpha\lt\Lambda`$ such that $`\psi_0(\Omega_\alpha)`$ is a standard term, this algorithm constructs the corresponding standard trio sequence $`M(\alpha)`$ directly from add units. Here $`\Lambda`$ is the least $`\Omega`$ fixed point.

The direct construction has been checked on finite families. Its correctness over the full domain remains unproved. The tests use the [prefix-search inverse](../../proof/en/translation.md), whose correspondence has been proved on the full domain.

The matrices themselves are in the [table](../../sheet/2/README-en.md).

The grammar is **the same** as in the [α < ε₀ page](../1/README-en.md); only the contents of the exponent slot change.
Write $`\alpha = \sum_i \omega^{\beta_i}`$. For each $`\beta_i\gt0`$, use $`1 + \beta_i' = \beta_i`$ and
$`\beta_i' = \sum_j \omega^{\gamma_{ij}}`$ to form a two-level CNF. Lay out the summands as additive units.

```math
M(\alpha) = U_1 +\!\!+ U_2 +\!\!+ \cdots +\!\!+ U_m .
```

### Structure

- add unit $`U_i = \omega^{\beta_i}`$
  - anchor
  - root — carries the leading $`1`$ of $`\beta_i`$
  - multiply unit $`S_{ij} = \omega^{\gamma_{ij}}`$
    - digit
    - **OT embedding** $`\mathrm{B}(\gamma_{ij})`$
- add unit $`U_i = 1`$ (when $`\beta_i = 0`$)
  - anchor
  - a z0 column

Exactly one thing differs from the [α < ε₀ page](../1/README-en.md): what sits below a multiply unit is generalized from the
primitive-sequence embedding $`\mathrm{PrSS}`$ to the **OT embedding** $`\mathrm{B}`$. For
$`\gamma \lt \varepsilon_0`$ we have $`\mathrm{B}(\gamma) = \mathrm{PrSS}(\gamma)`$, so
the α < ε₀ page is the special case of this one.

### Units (addition)

Same as the α < ε₀ page. Initialize the state $`r`$ (the $`x`$ of the previous add unit's root) to $`-1`$:

```math
\begin{aligned}
U_i &= (r{+}1,\ i{-}1,\ 0) +\!\!+ \mathrm{body}(\beta_i,\ r{+}2,\ i), & r &:= r+2
  &&(\beta_i \ge 1)\cr
U_i &= (r{+}1,\ i{-}1,\ 0) +\!\!+ (r{+}2,\ i,\ 0)
  &&&&(\beta_i = 0,\ \beta_{i-1} \ge 1)\cr
U_i &= (x_t{+}1,\ i,\ 0)
  &&&&(\beta_i = \beta_{i-1} = 0,\ \text{previous column} = (x_t, i{-}1, 0))
\end{aligned}
```

### Root and multiply units (multiplication)

With $`1 + \beta' = \beta`$ and $`\beta' = \omega^{\gamma_1} + \cdots + \omega^{\gamma_k}`$,

```math
\mathrm{body}(\beta,\ x_0,\ y) = \underbrace{(x_0,\ y,\ 1)}_{\text{R}}
  +\!\!+ \big[\, \underbrace{(x_0{+}1,\ y,\ 1)}_{\text{D}}
  +\!\!+ \mathrm{B}(\gamma_j,\ x_0{+}2) \,\big]_{j=1}^{k} .
```

### OT embedding (exponentiation and collapse)

First consider the case where the only fixed point used as an atom in $`\gamma`$ is $`\varepsilon_0`$. Rule 1 below extends this to general atoms.
For each summand $`\omega^\delta`$ place a $`\psi_0`$ node $`(x,0,0)`$ and write its
argument $`\mathrm{arg}(\delta)`$ as its row-0 children:

```math
\mathrm{B}(\gamma,\ x) = \big[\, (x,\ 0,\ 0)
  +\!\!+ \mathrm{arg}(\delta_j,\ x{+}1) \,\big]_{j=1}^{k},
\qquad \gamma = \omega^{\delta_1} + \cdots + \omega^{\delta_k} .
```

```math
\mathrm{arg}(\delta,\ x) = \begin{cases}
\varepsilon & (\delta = 0)\cr
(x,\ 1,\ 0) +\!\!+ \mathrm{B}(\delta \ominus \varepsilon_0,\ x)
  & (\delta = \varepsilon_0 + \delta',\quad \delta'\lt\varepsilon_0\cdot\omega)\cr
\mathrm{B}(\delta,\ x) & (0\lt\delta\lt\varepsilon_0\text{ or the first summand exceeds }\varepsilon_0)
\end{cases}
```

The second clause is the **uncollapse**. For $`\delta \lt \varepsilon_0`$ we have
$`\omega^\delta = \psi_0(\delta)`$, so the argument is just $`\delta`$. A leading summand of $`\varepsilon_0`$ calls for a different argument. Since
$`\varepsilon_0 = \psi_0(\Omega_1)`$ and
$`\varepsilon_0 \cdot \omega = \omega^{\varepsilon_0+1} = \psi_0(\Omega_1+1)`$, the rule
**turns the leading $`\varepsilon_0`$ of the argument back into an $`\Omega_1`$ leaf
$`(x,1,0)`$**. Here $`\delta \ominus \varepsilon_0`$ is what remains after dropping one
leading $`\varepsilon_0`$.

### When $`\alpha`$ is a collapse value $`\psi_0(\Omega_X)`$

The matrix of the subscript $`X`$ goes in unchanged:

```math
M(\psi_0(\Omega_X)) = (0,0,0)(1,1,1)(2,1,1) +\!\!+ \mathrm{shift}(M(X),\ 3).
```

**The anchor of $`M(X)`$, once shifted, is the $`\psi_0`$ node $`(3,0,0)`$** — anchor and
$`\psi_0`$ node are the same column, carrying both roles. Nothing inside $`X`$ is rewritten;
only $`x`$ moves.

For instance $`M(\omega) = (0,0,0)(1,1,1)`$ gives
$`M(\psi_0(\Omega_\omega)) = (0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)`$, and
$`M(\omega^\omega) = (0,0,0)(1,1,1)(2,1,1)(3,0,0)`$ gives
$`M(\psi_0(\Omega_{\omega^\omega})) = (0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,1,1)(5,1,1)(6,0,0)`$.

When $`\alpha = \Omega_1`$ no $`\psi_0`$ is applied, so that case is separate:
$`M(\Omega_1) = (0,0,0)(1,1,1)(2,1,1)(3,1,0)`$.

## Arithmetic on $`\Omega`$

So far $`\Omega`$ appeared inside $`\alpha`$ as at most one atom. In the region where
$`\alpha`$ itself is a sum, product or power of $`\Omega_v`$, **the grammar above carries
over unchanged once the atoms are widened to two families**. Implementation:
`tools/probe_eps_range.py` (CLI: `tools/build_omega_alpha.py`).

### Atoms

| atom | meaning |
|---|---|
| $`\Omega_v`$ | the $`v`$-th uncountable cardinal |
| $`\psi_v(X)`$ | a collapse value ($`\varepsilon_0 = \psi_0(\Omega_1)`$ is the special case) |

At index $`0`$ use $`\Omega_0=\psi_0(0)=1`$.

Before treating a collapse as an atom, split $`X=H+L`$. Take the leading summands at least $`\Omega_{v+1}`$ as $`H`$, leaving $`L\lt\Omega_{v+1}`$.

- If $`H\ne0`$, write $`\psi_v(X)=\omega^{\psi_v(H)+L}`$ and treat $`\psi_v(H)`$ as an atom.
- If $`H=0`$ and $`v\gt0`$, write $`\psi_v(X)=\omega^{\Omega_v+L}`$.
- If $`H=v=0`$, write $`\psi_0(X)=\omega^L`$.

Both $`\Omega_v`$ for $`v\gt0`$ and the atom $`\psi_v(H)`$ above are fixed points of $`x\mapsto\omega^x`$. Drop the outer power when its exponent is a single atom. For example, $`\omega^3\cdot\Omega_1=\omega^{3+\Omega_1}=\Omega_1`$.
The **level** of $`\alpha`$ is the $`v\gt0`$ satisfying $`\Omega_v\le\alpha\lt\Omega_{v+1}`$. Countable terms have no level.

### The base $`M(\Omega_v)`$

For $`\alpha=\Omega_v`$ with $`v\gt0`$, the first leaf has positive level. The basic block is
$`B = (0,0,0)(1,1,1)(2,1,1)(3,1,0) = M(\Omega_1)`$. With the lift
$`\mathrm{L}(x,y,z) = (x{+}1,\ y{+}1,\ z)`$, **finite $`v`$** closes up:

```math
M(\Omega_v) = B +\!\!+ \mathrm{L}(B) +\!\!+ \mathrm{L}^2(B) +\!\!+ \cdots +\!\!+ \mathrm{L}^{v-1}(B)
```

so one cardinal successor is one lift.

For general $`v`$, insert columns into $`M(v)`$. In its row-0 forest, a **digit** is a column with $`z=1`$ whose parent also has $`z=1`$.

- A **level column** has $`z=0`$, $`y\ge1`$ and no digit among its ancestors.
- The entire subtree under a digit embeds its argument, so exclude all descendants of digits.

1. if the last column of $`M(v)`$ is a level column, drop it;
2. under the root anchor and under every remaining level column $`c`$, insert the tail of
   $`B`$, namely $`(1,1,1)(2,1,1)(3,1,0)`$, with $`y`$ lifted by $`c_y`$;
3. write out row-0 depth as $`x`$.

For finite subscripts we checked agreement with the closed form for $`v=1,\ldots,6`$.

For instance, let $`v=\psi_0(\Omega_2)`$. Then

```math
\begin{aligned}
M(v)&=(0,0,0)(1,1,1)(2,1,1)(3,0,0)(4,1,0)(5,2,0),\cr
M(\Omega_v)&=B\, (1,1,1)(2,1,1)(3,0,0)(4,1,0)(5,2,0).
\end{aligned}
```

Keep the final $`(5,2,0)`$ because it descends from the digit $`(2,1,1)`$. The old rule deleted it and produced the same matrix as $`M(\Omega_{\varepsilon_0})`$. With subscript $`v+1`$, this column still receives no copy of the tail of $`B`$.

Rules 1-10 below are how a general $`\alpha`$ containing $`\Omega_v`$ is written.

### Rule 1. Row 1 is a copy of row 0 one storey up

An add term $`\omega^\delta`$ becomes **one column** whose children spell the remainder:

```math
\mathrm{strip}(\delta) = \begin{cases}
X + \psi_v(X)\cdot(c{-}1) + \rho & (\delta = \psi_v(X)\cdot c + \rho)\cr
\Omega_v\cdot(c{-}1) + \rho & (\delta = \Omega_v\cdot c + \rho)\cr
\delta & (\text{otherwise — absorbed})
\end{cases}
```

The first branch is the general form of the reverse collapse ($`\mathrm{arg}`$) above; the
second is new. For $`\delta \lt \Omega_1`$ the column is a $`\psi_0`$ node $`(x,0,0)`$; for
$`\delta \ge \Omega_1`$ it is a level-$`v`$ column representing
$`\omega^{\Omega_v + d} = \Omega_v \cdot \omega^{d}`$.
**Only the $`1`$ is replaced by $`\Omega_v`$: row 1 repeats the structure of row 0.**

Examples (in a $`\psi_0`$ argument, written from $`x`$):
$`\Omega`$ → $`(x,1,0)`$, $`\Omega\cdot2`$ → $`(x,1,0)(x,1,0)`$,
$`\Omega^2 = \omega^{\Omega\cdot2}`$ → $`(x,1,0)(x{+}1,1,0)`$,
$`\Omega^\Omega`$ → $`(x,1,0)(x{+}1,1,0)(x{+}2,1,0)`$.

### Rule 2. Write the add units from left to right

- Start with $`(r,h)=(-1,0)`$. Here $`r`$ is the depth of the previous root and $`h`$ the height of the current anchor.
- For the summand $`\omega^\beta`$, write $`(r+1,h,0)`$. Skip this column if the previous summand was $`1`$, since its last column doubles as an anchor.
- Place the root at $`(r+2,h+1,1)`$, using $`x=r+1`$ if the anchor was skipped. For $`\beta=0`$, change the root's $`z`$ to $`0`$. Otherwise use the opening rules to write each digit and its argument.
- Each copy in rule 6 shifts subsequent coordinates. Update $`(r,h)`$ to the coordinates of the current copy of the new root.

For example, the first summand of $`\Omega_1+\delta`$ is $`\omega^{\Omega_1}`$. Processing the leaf for $`\Omega_1`$ constructs both the base $`B`$ and the unit that follows it.

### Rule 3. Choose the ancestor that supplies the level

Suppose a leaf for $`\Omega_v`$ is needed at depth $`x`$. Write $`V(i)`$ for the index of column $`i`$ in the [definition of the valuation](../../proof/en/translation.md).

- Temporarily append $`(x,1,0)`$. Follow its row-0 ancestors, nearest first. Choose the first column $`i`$ with $`z_i=0`$ and $`V(i)\lt v`$. Skip candidates whose index computation cycles through the unfinished digit.
- Find the residual $`D`$ such that $`V(i)+D=v`$. Remove the common leading summands in order. Any smaller summands remaining on the left are absorbed by the first remaining summand on the right.
- Write $`D=\omega^{b_1}+\cdots+\omega^{b_k}`$, expanding coefficients into repeated summands. Apply rules 4–6 to these summands in order.

### Rule 4. Place the leaf

- For the current ancestor $`i`$ and summand $`\omega^b`$, append the leaf $`(x,y_i+1,0)`$ at position $`n`$.
- On the last summand, if writing continues after this leaf, check the index under an ordinary continuation. A temporary sibling $`(x,0,0)`$ triggers any implicit upgrade from an ancestor.
  - If $`V(n)=v`$, remove the temporary sibling and continue directly.
  - If the index differs or its computation cycles, remove the temporary sibling and apply rules 5–6.
- In all other cases proceed to rule 5.

Leaf height alone cannot decide this choice. For example, $`M(\Omega_{\Omega_2}+\Omega_2)`$ and $`M(\Omega_{\Omega_2}+\Omega_3)`$ end in $`(9,2,0)`$ and $`(9,3,0)`$, respectively. The old rule gave $`(9,3,0)`$ for both.

### Rule 5. Write the upgrade marker

- If $`b=0`$, omit the marker and put $`s=1`$.
- If $`b\gt0`$, put $`s=2`$ and write $`\mathrm{body}(b,x_i+1,y_i+1)`$ with root $`(x_i+1,y_i+1,1)`$. Apply the same rules recursively to its digits and their leaves.
- Stop here if this is the last summand and nothing follows. Otherwise proceed to rule 6.

This is Hexirp's upgrade effect. The marker can itself include columns with $`z=0`$.

| Matrix | Final leaf and subsequent columns |
|---|---|
| $`M(\Omega_\omega+\Omega_1)`$ | $`(7,1,0)`$ |
| $`M(\Omega_\omega\cdot2)`$ | $`(7,1,0)(1,1,1)`$ |
| $`M(\Omega_\omega\cdot2+1)`$ | $`(7,1,0)(6,3,0)(7,4,0)`$ |
| $`M(\Omega_{\Omega_{\Omega_1}}\cdot2)`$ | $`(10,3,0)(4,3,1)(5,3,1)(6,2,0)(2,2,1)(3,2,1)(4,1,0)`$ |

### Rule 6. Copy a storey

Let $`P_1`$ be the row-1 parent. If recursion in rule 5 copied the leaf at position $`n`$, follow the copies in order to obtain its current position. Move $`i`$ by the same amount, preserving the length $`n-i`$.

- For $`i\le j\lt n`$, append the following columns in order after the marker.

```math
(x_j+s,\;y_j+\eta_j,\;z_j),\qquad
\eta_j=\begin{cases}
1 & (P_1^a(j)=i\text{ for some }a\ge0)\cr
0 & (0\lt\delta\lt\varepsilon_0\text{ or the first summand exceeds }\varepsilon_0)
\end{cases}
```

- Take the first position of the copy as the new $`i`$. The copied leaf will have first coordinate $`x'=x_n+s`$.
  - If summands remain, put $`x=x'`$ and return to rule 4.
  - On the last summand append $`(x',y_i,0)`$. This preserves the level already specified, so the height stays at $`y_i`$.
- Shift the coordinates of later digits and add units by $`(s,1)`$ for this storey. Include the displacements of any nested copies as well.

For example, in the last copy for $`\Omega_\omega\cdot\Omega_1+\Omega_3`$, the column $`(6,1,0)`$ becomes $`(7,1,0)`$ because its row-1 parent lies outside the copied segment.

### Rule 7. Resume the remaining digits and summands

- Write each further digit of the current add unit as a child of the relocated root. A copy that supplies the first digit still leaves the later digits to be written.
- If another add unit follows, return to rule 2.
- For a continuation outside a collapse argument, apply the restriction in rule 9 when deciding whether the leaf in rule 4 has a continuation.

The end of $`M(\Omega_{\Omega_1+1}\cdot\omega)`$ is $`(6,4,1)(7,3,0)(6,4,1)`$. The last $`(6,4,1)`$ represents the factor $`\omega`$.

### Rule 8. Uncountable subscripts

The marker in rule 5 is itself an add unit even for an uncountable subscript. For example, the leaf naming $`\Omega_{\Omega_1}`$ requires a digit for $`\Omega_1=\omega^{\Omega_1}`$, and that digit has a leaf naming $`1`$. Returning to rule 3 at each stage lets each leaf select its own ancestor.

### Rule 9. Spelling the relative subscript of a collapse argument

The sheet writes $`\psi_{\Omega_{v+1}}(X)`$ for $`\psi_v(X)`$ in ordinary subscript notation.
Split the argument as $`X=H+L`$. The initial segment $`H`$ contains all summands at least $`\Omega_{v+1}`$, and $`L\lt\Omega_{v+1}`$.

- For $`H=0`$ and $`v=0`$, write $`\omega^L`$.
- For $`H=0`$ and $`v\gt0`$, write $`\Omega_v\cdot\omega^L=\omega^{\Omega_v+L}`$.
- For $`H\ne0`$, write $`\omega^{\psi_v(H)+L}`$. The summands of $`L`$ become subsequent digits of the same unit.

#### Continuing from the collapse column

Suppose we have already placed column $`(x,y,0)`$ for $`\psi_v(H)`$. When $`H\ne0`$, write its children as follows.

- For $`H=\Omega_{v+1}\cdot n`$, place $`n`$ copies of $`(x+1,y+1,0)`$.
- More generally, for $`H=\Omega_{t_1}+\cdots+\Omega_{t_n}`$ with $`n\ge2`$, share prefixes as described under “Sums of cardinals” below.
- If $`H`$ is a single summand $`\omega^{\Omega_t+Y}`$ with leading cardinal $`\Omega_t`$ and $`t\gt v`$, proceed in this order.
  1. Find $`\delta`$ such that $`v+\delta=t`$. Cancel the common initial summands in Cantor normal form. Once the remainder on the $`v`$ side falls below the leading summand on the $`t`$ side, that summand absorbs it.
  2. Write the additive units of $`\delta`$ using the collapse column as the first anchor. The first root is $`(x+1,y+1,1)`$, or $`(x+1,y+1,0)`$ when the first summand is $`1`$. Insert storeys as in Rule 6.
  3. If $`Y\ne0`$, write $`Y`$ as **children of the last unit’s root**. Even if digits follow the root, the children have depth equal to the root’s depth plus $`1`$.
- Use the argument embedding of Rule 10 for the remaining shapes. For compound arguments of countable collapses, first perform the rewriting associated with uncollapsing.

#### Sums of cardinals

For each $`t_j`$ find $`\delta_j`$ with $`v+\delta_j=t_j`$. List its summands with multiplicity.
Write the lists together by the following recursion, using the collapse column as the initial anchor.

1. Group consecutive lists with equal first summands whenever every list in the group has further summands. Write the common first summand only once. Write each final summand separately.
2. At an anchor $`(a,b,0)`$, write $`(a+1,b+1,0)`$ for a first summand of $`1`$. For an infinite first summand, start its body at $`(a+1,b+1,1)`$ and append $`(a+2,b+1,0)`$ if further summands remain. If a storey was inserted, use the shifted coordinates.
3. When further summands remain, take the last column just written as the new anchor. Copy the columns after the original anchor and before this group under the new anchor. Increase $`x`$ by the difference in anchor depths. Increase $`y`$ by $`1`$ for columns whose row-1 ancestors include the original anchor, with one exception. A leaf under a digit keeps its height if it refers directly to the anchor without an upgrade. Remove the first summand of each list in the group and recurse.
4. If an earlier group moved the anchor, follow the row-0 ancestors back towards the original anchor of this list. Choose the deepest column with $`z=0`$ whose index is strictly below the next subscript. Read each candidate’s index with a temporary ordinary child present. Remove the leading summands already supplied by that anchor before starting the next group. Repeat the choice for every subsequent subscript.

Use the same procedure for the subscripts of summands $`\Omega_{t_j}\cdot\omega^{Y_j}`$ with $`Y_j\lt\Omega_1`$. When $`Y_j\ne0`$, write $`Y_j`$ as children of the last root. If the preceding upgrade marker has the required index and has no children other than digits, reuse it as that root. For example, in $`\psi_0(\Omega_{\Omega_\omega}+\Omega_\omega\cdot\omega)`$ the $`\omega`$ marker for the first summand’s leaf receives a child representing $`1`$ from the second summand.

For example, in $`\psi_1(\Omega_3+\Omega_3)`$ both differences are $`1+1`$.
Sharing the first $`1`$ and writing the last $`1`$ twice gives $`(5,2,0)(6,3,0)(6,3,0)`$ after the collapse column $`(4,1,0)`$.
For $`\psi_1(\Omega_\omega+\Omega_3)`$ the differences are $`\omega`$ and $`1+1`$.
Copying the earlier $`(5,2,1)`$ under the anchor $`(5,2,0)`$ gives $`(5,2,1)(5,2,0)(6,3,1)(6,3,0)`$.

#### Which anchors a continuation affects

Number positions from $`0`$. Normally a continuation affects an anchor at position $`i`$ exactly when $`i\lt b`$.

- Set $`b=0`$ at the end, and $`b=\infty`$ when another term or digit follows within the same sequence.
- A continuation outside a collapse at position $`p`$ cannot affect markers anchored inside it. If $`Y=0`$, pass the bound $`\min(b,p)`$ to the end of $`\delta`$. If $`Y\ne0`$, a child follows inside the collapse, so pass $`\infty`$.
- Between groups of cardinal summands, let $`a`$ and $`b`$ be the positions of the initial and current anchors of this list. Continue if $`i\lt a`$, or if $`a\le i\le b`$ and the next subscript is strictly larger than the index requested by the current leaf.
- For the test in Rule 6, use the position of the anchor chosen before inserting storeys. If a copy moves the last included column $`b-1`$, move the bound to the position just after its copy before processing the next group.
- A copy starting at or after the collapse column leaves the outer coordinates unchanged. When the copy includes the preceding column, shift the outer coordinates by the displacement of that column.

For example, $`\psi_\omega(\Omega_{\Omega_\omega})`$ gives $`\delta=\Omega_\omega`$.
The final columns are $`(6,2,1)(7,2,1)(8,1,0)(1,1,1)`$. The last marker starts at the root anchor.
For $`\psi_{\Omega_1}(\Omega_{\psi_\omega(\Omega_{\omega+1})})`$ in ordinary subscript notation, $`\delta=\psi_\omega(\Omega_{\omega+1})`$.
The marker $`(2,2,1)`$ under $`(1,1,0)`$ now starts a new storey, and the final $`(11,2,0)`$ has child $`(12,3,0)`$.

### Rule 10. Shared prefixes in compound arguments

For compound arguments outside the cases of Rule 9, reuse existing columns. Compare $`M(v)`$ for the subscript of $`\Omega_v`$ with the staircase of anchors and the matrices supplied by ancestors and siblings.

- Share the common prefix up to the deepest available level column at the current depth. Exclude columns beneath digits.
- When moving the remaining columns, lift only the entries whose heights are relative.
- If a parent and child marker have equal heights and only lower subtrees follow, attach subsequent children to the parent marker. For example, $`\Omega_{\omega^2}\cdot\omega`$ is written $`(1,1,1)(2,1,1)(2,0,0)`$.

### Validation

Run the [direct construction](../../../tools/probe_eps_range.py) and [regression tests](../../../tools/test_probe_eps_range.py) from the repository root.

```sh
python3 tools/probe_eps_range.py 'W_psi_0(W_2)'
python3 tools/probe_eps_range.py
python3 -m unittest tools.test_probe_eps_range
```

To extend the exhaustive test from ten to eleven occurrences of $`\psi`$, run the following command.

```sh
TRIO_PSI_LIMIT=11 python3 -m unittest tools.test_probe_eps_range.ConstructionTest.test_small_pure_terms
```

We used the expressions from [all 812 extracted rows](../../../tools/omega_alpha_rows.tsv), constructing matrices without consulting the matrix column. The reference implementation uses [prefix search](../../python/README.md).

| Reference | Match | Mismatch |
|---|---:|---:|
| Prefix-search inverse | 812 | 0 |
| Matrix column of the table | 777 | 35 |

- The 811 distinct standard terms produced 811 distinct matrices. Rows 4369 and 4392 represent the same term by absorption as above.
- Of the 35 differences from the table, 27 have nonstandard matrices in the table. The other eight table matrices evaluate to different terms. These are rows 3480, 3552, 3706, 3709, 3923, 4303, 4369 and 4496.
- Separate comparisons with the inverse covered 1,843 arithmetic cases, 438 compound cases and 183 collapses of sums of two cardinals. We excluded 136, 147 and 21 generated cases, respectively, because $`\psi_0(\Omega_\alpha)`$ was not a standard term.
- We also checked standardness and round trips for 404 cases of $`\alpha=\Omega_{\psi_v(\Omega_t+\Omega_u)+d}`$ with $`d\in\{0,1\}`$. The same standardness condition excluded 20 further cases.
- Further round trips used the same outer form with sums of cardinals multiplied by countable factors (1,040 cases) and sums of three cardinals (866 cases). Standardness excluded 72 and 90 cases respectively.
- Count occurrences of $`\psi`$ including subscripts, with $`\Omega_t=\psi_t(0)`$. For all 59,966 standard terms $`\psi_0(\Omega_\alpha)`$ with $`\alpha\gt0`$ and at most eleven occurrences (13,747 with at most ten), we checked that the matrix was standard and evaluated back to the given term.

These finite checks leave two general obligations. Show that every copy preserves standardness and that the spelling of arguments and the upgrades produce the intended indices and values.

## Extension to the gap rows (general $`\psi_0(X)`$)

The numbers below record the results before this revision.

The rules above are for the pure rows $`\psi_0(\Omega_\alpha)`$. For the other rows of the
sheet (the gap rows) the builder first lowers the label $`X`$ to the form the matrix writes
(`lower`), then lays the columns unit by unit (`block`). The sheet's labels are normal forms
(the largest form in each argument) while the matrices are terms, so a lowering convention is
needed between them. Measured by `tools/probe_gap.py`.

| | match | mismatch |
|---|---|---|
| pure rows | 754 | 58 (27 of them non-standard) |
| gap rows (the 3868 with a readable label) | **2149** | 1719 |

The main conventions (details in notes, entries 777 and 778):

1. **Finite lowering**: in the argument of $`\psi_v`$, the part $`H`$ above level $`v{+}1`$ is
   one column $`\psi_{v+1}(H)`$ ($`\psi_0(\Omega_2+\psi_1(\Omega_2)\cdot\omega) = D_0 D_1(D_2 0 + 1)`$).
2. **Storeys inside a collapse argument**: when the columns of $`H`$ write a level-$`(v{+}1)`$
   leaf under a marker of the same depth ($`\Omega_\omega\cdot\Omega = (1,1,1)(2,1,0)`$), a
   higher level after it would read that leaf as the marker's level. So $`H`$ is cut at that
   leaf into $`B`$ and written $`B+\psi_{v+1}(H)+R`$. The same happens at level $`\omega`$.
3. **The upgrade suffix**, and when the next unit absorbs it.
4. **Cardinal-index $`\psi_{\Omega_{u+1}}`$** is the column of a level-$`u`$ marker, and its
   argument is written with the column's own spelling as the ladder. It can absorb the
   summands before it.
5. **Shared ladders**: what sibling units wrote (all of it, or from their last top unit on) is
   also a ladder. When the part after the shared level column starts with a marker, a storey
   copy goes before each deeper column ($`\Omega_{\omega2}+\Omega_{\omega+2} = \ldots(3,2,0)(4,3,1)(4,3,0)`$).
6. **Where children hang**: when a spelt level ends in a marker pair of equal depth, its
   children hang from the first marker ($`\Omega_{\omega^2}\cdot\omega = (1,1,1)(2,1,1)(2,0,0)`$).

Fifteen sheet errors found along the way (6 labels, 9 matrices) were corrected in the sheet,
with notes in column I.

### Check by an independent evaluator

For the direction matrix → ordinal there is Ytosk's evaluator (an algorithm that turns a matrix
into an Extended Buchholz term below SRO,
[Googology Wiki](https://googology.fandom.com/wiki/User_blog:Ytosk/Algorithm_that_changes_BMS_matrices_into_ordinals_up_to_SRO)).
It is defined in Lean in [`Ytosk/lean/Ytosk/Eval.lean`](../../../Ytosk/lean/Ytosk/Eval.lean) (the functions v, o, SF).
The sheet's last row psi(I) is exactly SRO, the upper end of the evaluator's range.

- **The Lean version and the JavaScript one** (https://github.com/hemisemidemipresent/bms) give
  the same term on all 4767 matrices of the sheet (11 of them have no value, because v and o
  call each other in a cycle; SRO is one of them).
- **The value of the sheet's matrix equals its label** on **4428** of the 4680 labelled rows.
- **Round trip of the builder**: taking "standard under `bms -s` and eval(builder's matrix) =
  label" as correctness, without looking at the sheet, gives **2967 / 4680** rows. Of the 2903
  rows where the builder equals the sheet, 2899 pass it. 68 rows differ from the sheet but pass.
- Measured by `tools/probe_ebocf.py` (its `rt` mode needs only Lean).

This check found 17 sheet errors, now corrected with notes in column I:
- 9 labels: 1532, 2025, 2654, 2816, 3077, 3319, 3694, 3777, 4384. Each label is out of order
  with a neighbouring label, and the value of the matrix lies between them.
- 8 matrices: 1287, 1433, 1787, 1816, 2009, 2817–2819: the same matrix as a neighbour, out of
  order, or a missing parenthesis. Rows 2817–2819 have (4,1,0) where (4,2,0) belongs; the BM4
  expansion [1] of row 2820 has the label's value. The builder used to have a special rule to
  match these three rows; it is removed.

The 27 sheet matrices with broken parentheses (such as `(3,2,1(4,2,1)`) are now read by the
normalization (rule 4 of `tools/normalize_sheet.py`); before, the broken column was dropped.

27 rows remain where both the sheet's matrix and the builder's are standard and in order, but
the evaluator gives the sheet's matrix a value other than the label. At the time, the correctness of the evaluator was open, so these cases were left undecided. See the [proof of correspondence](../../proof/en/equivalence.md) for the current valuation.
