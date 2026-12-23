# A four-slope bound below 7/4

**PROVED in Lean.** Let $G\subset\mathbb R^2$ be finite. Let $M$ be the largest of the four image sizes for $x,y,x+y,x+2y$, and let $L$ be the number of distinct values of $x-y$. Then

$$
\boxed{L^{4255}\le M^{7446}},\qquad
\frac{7446}{4255}=\frac74-\frac1{17020}.
$$

[KatzTao.Mid.four_slope](KatzTao/Power.lean) states the bound directly with all five images written out. It has no graph hypotheses and no multiplicative constant.

The point of the proof is to keep two labels from **the same pair** of points on a sum line. They have a common midpoint $d=x-y$. Near the old exponent these labels would form a dense graph on a small set of endpoints, with many possible displacements but few occurrences of each midpoint. We count how the displacements force further popular differences of that same endpoint set. This handles the dense case without a cap on the multiplicity of any trail.

## 1. Two labels for one partner

**PROVED.** Keep one point of $G$ for each difference, obtaining $E$ with $|E|=L$. Only $L>M>0$ needs an argument. Write $X,Y,S,T$ for the four images of $E$ in the order above.

Set $h=\lfloor L/(2M)\rfloor+1$. Discard the sum lines containing fewer than $h$ points. There are at most $M$ lines, so this loses at most $M(h-1)\le L/2$ points. For each remaining point choose exactly $h$ partners on its sum line, allowing itself. Denote the resulting ordered pairs by $R$. We have
$$
|R|\ge Lh/2\ge L^2/(4M),\qquad 2hM\le4L.
$$
See [select_pairs](KatzTao/Reduction.lean).

Take $((x,y),(x',y'))\in R$. Write $s=x+y=x'+y'$, $t'=x'+2y'$ and $d=x-y$. The two labels satisfy

$$
a=d+y'=t'-2y=2x-x',\qquad
b=d-y'=x'-2y=2x-t'.
$$

Each has two descriptions using only the original projections.

| Label | First pair of readings | Second pair of readings |
|---|---|---|
| $a$ | $(y,t')$ | $(x,x')$ |
| $b$ | $(y,x')$ | $(x,t')$ |

For each row of the table the first pair fixes the label. Within that class all second pairs are distinct, since the two pairs of readings together recover both points. The second pair also fixes the label.

Let $D=\lfloor |R|/(4M^2)\rfloor$. In each row discard classes of the first pair of size at most $D$, testing on the original $R$. This costs at most $2DM^2$ pairs in total. The surviving set $U$ has size at least $|R|/2$. Each surviving label uses at least $D+1$ distinct second pairs in the original $R$, disjoint for distinct labels in that row. Thus for $P$ the union of the two sets of surviving labels,

$$
|P|\le \frac{2M^2}{D+1}\le\frac{8M^4}{|R|}\le\frac{32M^5}{L^2}.
$$

Map each survivor to $(a,y')$. This map is injective. Its midpoint $a-y'=d$ recovers $(x,y)$ by the choice of $E$, and then $s,y'$ give $x'$. The other endpoint is $a-2y'=b$. We obtain a family $F$ with
$$
|F|\ge L^2/(8M),\qquad
(a,z)\in F\ \Longrightarrow\ a,a-2z\in P,\quad z\in Y.
$$
Each midpoint occurs at most $h$ times by our original partner choice. These are the [simultaneous pruning and injection lemmas](KatzTao/SameSum.lean).

## 2. The midpoint estimate

**PROVED.** Consider any nonempty finite $P\subset\mathbb R$, with $N=|P|$. Use an alphabet of at most $W$ real shifts and a family $F$ of pairs $(a,z)$ with $a,a-2z\in P$ and $z$ in the alphabet. Assume every $a\in P$ has at least $W/q$ shifts in $F$, and every midpoint $a-z$ occurs at most $H$ times. For positive integers $q,K$ with $K\ge16q$, [midpoint_bound](KatzTao/Growth.lean) gives

$$
W^7\le K^{1064}N^2 H^5. \tag{1}
$$

### Popular shifts

For an integer $k\ge1$ let
$$
r(u)=|\{a\in P:a-2u\in P\}|,\qquad Z_k=\{u:kr(u)\ge N\},\qquad z_k=|Z_k|.
$$
These sets include all qualifying real shifts, regardless of the alphabet. There are $N^2$ ordered pairs of endpoints, so $z_k\le kN$. Also $W\le K z_K$. Indeed there are at least $NW/q$ pairs in $F$, of which at most $NW/K$ use shifts outside $Z_K$. Each remaining shift accounts for at most $N$ pairs.

The key estimate is

$$
z_k^2 W \le K k^3 H\, z_{2k^2}\, z_{8qk^4}. \tag{2}
$$

We can require the first shift to meet the stronger threshold because we check it before the second application of Cauchy–Schwarz.

### Counting the configurations

Put $Z=Z_k$ and $J=\sum_{u\in Z}r(u)$. In particular $kJ\ge Nz_k$. The $J$ pairs counted here are all links $(a,u)$ with $u\in Z$ and $a,a-2u\in P$.

1. **Use two links at $a$.** By Cauchy–Schwarz there are at least $J^2/N$ triples $(a,u,v)$ with both links present. Set $i=v-u$. For fixed $u,v$, the two points $a-2u,a-2v$ show that there are at most $r(i)$ starts. Discard triples with $i\notin Z_{2k^2}$. This costs at most $Nz_k^2/(2k^2)\le J^2/(2N)$ triples.

2. **Match two surviving triples.** Match $(a,u,v)$ and $(b,u,t)$ at $(u,c)$ where $c=a-2v=b-2t$. There are at most $Nz_k$ matching keys. A second Cauchy–Schwarz gives at least
   $$
   \frac{J^4}{4N^3 z_k}\ \ge\ \frac{J z_k^2}{4k^3}
   $$
   ordered matches. All these counts include repetitions. See [selected_lower and square_lower](KatzTao/Popular.lean).

3. **Add a shift from $F$.** For each match choose $(a,y)\in F$. This yields at least $Jz_k^2W/(4qk^3)$ choices. Set $j=u+v-t-y$. The identity
   $$
   (a-2y)-2j=b-2u
   $$
   exhibits two points of $P$. For fixed $u,v,t,y$, the first of these points determines $a$ and hence the whole configuration. At most $Nz_k^3W/(8qk^4)$ choices have $j\notin Z_{8qk^4}$. This is at most half the preceding lower bound. See [trials_lower and rare_bound](KatzTao/Midpoint.lean).

4. **Read the midpoint.** Record $((b,t),i,j)$. There are at most $Jz_{2k^2}z_{8qk^4}$ records, since $(b,t)$ itself is a link. Now
   $$
   b-t+i+j=a-y.
   $$
   The midpoint gives at most $H$ choices of $(a,y)$. Each fixes $c=b-2t$, $v=(a-c)/2$ and $u=v-i$. This is [good_bound](KatzTao/Midpoint.lean).

Since $0\in Z_k$, we have $J>0$. Comparing the two counts cancels $J$ and proves (2). The proof uses the actual number of links in the record count, which saves a factor of $k$.

### Five iterations

Here is [the iteration](KatzTao/Growth.lean) with integer exponents. At stage $n$ bound, simultaneously for every $k\ge1$,

$$
z_k^4 W^{2n}\le K^\alpha k^{2\beta}N^4 H^{2n}.
$$

The initial pair $(\alpha,\beta)=(0,2)$ follows from $z_k\le kN$. Write $r=2k^2$ and $s=8qk^4$. Taking the geometric mean at $r,s$ gives
$$
z_r^2 z_s^2 W^{2n}\le K^\alpha(rs)^\beta N^4 H^{2n}.
$$
Use $rs\le Kk^6$ and square (2). The next stage has exponents
$$
(\alpha,\beta)\longmapsto(\alpha+\beta+2,\,3\beta+3).
$$

| Stage | $\alpha$ | $\beta$ |
|---|---:|---:|
| 0 | 0 | 2 |
| 1 | 4 | 9 |
| 2 | 15 | 30 |
| 3 | 47 | 93 |
| 4 | 142 | 282 |
| 5 | 426 | 849 |

At $k=K$, the starting bound $W\le K z_K$ yields $W^{14}\le K^{4+426+1698}N^4 H^{10}$. Taking the square root gives (1).

## 3. Applying the midpoint estimate

**PROVED.** Return to $P,F,h$ of Section 1. Here $F$ need not have high minimum degree. To ensure minimum degree, allow both orientations and put $W=2M$. The shifts now lie in $Y\cup(-Y)$. Write $N=|P|$ and $q_0=\lfloor NW/|F|\rfloor+1$. For $A\subseteq P$ let $F_A$ be the original pairs with both endpoints in $A$. Maximize
$$
q_0 |F_A|-W|A|.
$$
The maximum is positive by taking $A=P$. Removing one point would lose at least $W/q_0$ incident original pairs. At most two of them give the same shift when oriented out of that point. Thus adding the reverse pairs $(a-2y,-y)$ to $F_A$ gives minimum degree at least $W/(2q_0)$ and midpoint multiplicity at most $2h$.

Apply (1) with $q=2q_0$ and $K=32q_0$. Since $|F|\le NW$, [symmetric_bound](KatzTao/Symmetric.lean) gives
$$
K|F|\le64NW,\qquad W^7\le K^{1064}N^2(2h)^5.
$$

Use $|F|\ge L^2/(8M)$, $N\le32M^5/L^2$ and $2h\le4L/M$. The two inequalities become
$$
KL^4\le 32768 M^7,\qquad M^2\le 1048576 K^{1064}L.
$$
The second uses the weaker left side $M^7\le W^7$. This explains the fifth iteration. At $L=M^{7/4}$ the first inequality bounds $K$ by a constant, while the second requires $K^{1064}\ge M^{1/4}/1048576$. Eliminating $K$ gives

$$
L^{4\cdot1064-1}\le 1048576\cdot32768^{1064} M^{7\cdot1064-2}.
$$

This is [reduction](KatzTao/Reduction.lean) followed by [eliminate](KatzTao/Power.lean).

## 4. Removing the constant

**PROVED.** Combine two difference-injective real graphs by mapping pairs of points to $(x_1+\lambda x_2,y_1+\lambda y_2)$. Distinct ordered pairs of differences give different outputs $d_1+\lambda d_2$ for all but finitely many $\lambda$. Choose any other $\lambda$. Graph sizes multiply and each projection size is at most the product of the corresponding sizes.

Iterating gives $L^m$ points at scale at most $M^m$ for every $m\ge1$. If $L>M$, the same constant bounds $(L^{4255}/M^{7446})^m$ for all $m$. This forces the ratio to be at most one. The case $L\le M$, including the empty set, is immediate. [Power.lean](KatzTao/Power.lean) implements this argument by an integer inequality, and checks $4\cdot7446+1=7\cdot4255$.

## Literature check

Checked 23 December 2026. The [optimizationproblems 3c table](https://teorth.github.io/optimizationproblems/constants/3c.html) lists $7/4$ as the upper bound for these four input slopes and output $-1$. [Katz and Tao](https://arxiv.org/abs/math/9906097) give the original estimate.

I searched arXiv for the fixed four-slope problem, restricted sums and differences, and arithmetic Kakeya. I found no smaller published upper bound for this fixed tuple. [Katz and Tao’s later iteration](https://arxiv.org/abs/math/0102135) allows other slopes. [Tao](https://arxiv.org/abs/2511.15135) studies the role of rational complexity. [Farnamfar](https://arxiv.org/abs/2611.19594) treats the three-input constant 3b.

[Bronder’s four-slope manuscript, Section 4](https://github.com/Aargau/katz-tao-four-slope/blob/main/paper/katz_tao_four_slope.tex) uses the label $d+y'$ from a same-sum partner. The proof here pairs it with $d-y'$ from that very partner and iterates a count on their shared endpoint set. I make no priority claim.

