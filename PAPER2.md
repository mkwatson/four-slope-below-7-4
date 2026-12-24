# A doubled collision for the four-slope problem

## 1. The problem

Let $E$ be a finite subset of the real plane. Write $X,Y,S,T,D$ for the cardinalities of its images under the maps
$$
(x,y)\longmapsto x,\quad y,\quad x+y,\quad x+2y,\quad x-y,
$$
respectively. Put $M_4=\max(X,Y,S,T)$. The constant $C_{3c}$ is the infimum of the exponents $r$ for which $D\le M_4^r$ for all such sets with $M_4>1$.

*Theorem 1 (3c).* For every finite $E\subseteq\mathbb R^2$,
$$
D^{2553}\le X^{1298}Y^{1255}S^{1271}T^{642}\le M_4^{4466}.
$$
In particular,
$$
C_{3c}\le\frac{4466}{2553}=\frac74-\frac7{10212}<\frac{5152}{2945}.
$$
For $M_4>1$ we also have $2553\log D+4/M_4^3\le4466\log M_4$. For every finitely supported joint law of real variables $x,y$,
$$
2553H(x-y)\le1298H(x)+1255H(y)+1271H(x+y)+642H(x+2y).
\tag{1}
$$

The main Lean theorem is [`KatzTao.Double.four_slope`](KatzTao/Double.lean). The same file contains `weighted_four`, `gain` and `weighted_entropy`. The finite correction is [`Double.strict_four`](KatzTao/Strict.lean). We omit the prefix `KatzTao.` below. Names beginning with `C3b.` belong to the [entropy library](KatzTao/Record).

The exponent $7/4$ is due to [Katz and Tao](https://doi.org/10.4310/MRL.1999.v6.n6.a3). As in the [earlier counting argument](PROOF.md), select one point per difference and pair points of equal sum. Each pair gives two labels with midpoint equal to the first difference. We study couplings of their marginal laws.

Seven applications of the crossing in §3 leave eight edges to pair. The saving comes at the pairing step. Draw two independent triples conditional on a displacement and an endpoint. We count the entropy of the full sample twice, using the displacement of one output and the endpoints of the other. Exchangeability then cancels two terms that would otherwise require separate estimates.

For Theorem 1 we need only Shannon inequalities on the extended law and the identities of a conditional copy. Section 6 gives the sharp exponents for three successive systems of scalar rules. Sections 7 and 8 treat three projections, Section 9 treats integer sumsets and Section 10 treats six projections.

The three-projection proof uses non-Shannon inequalities. These already occur in work on 3a by [Kleinwaks](https://github.com/kleinwaks/sum-difference) and on 3b by [Tomar](https://www.mefyi.com/papers/sum-difference-exponents/sum-difference-exponents.pdf) and the [C3bRecord contributors](https://github.com/Dimweaker/c3b-katz-tao-5435582-2985125/tree/f1fde600a40895638dd1fa5d4051adcf8f8f33b1). Here we vary the coefficients in one of the two inequalities used in the seven-vertex argument.

Numerically, the four-slope exponent drops from $1.749405772496$ to $1.749314531923$. The gain for three projections over the preceding bound in Section 7 is about $3.52\times10^{-10}$.

### Entropy conventions

All logarithms are natural. For a variable $U$ with finite law $p$ we write $H(U)=-\sum_{p(u)>0}p(u)\log p(u)$ and $H(U\mid V)=H(U,V)-H(V)$. The latter is the mean entropy of the conditional laws, by factoring the joint mass. For any probability mass $q$ positive on the support of $p$,
$$
H(U)\le-\sum_{p(u)>0}p(u)\log q(u).
$$
Indeed, average $\log(q/p)\le q/p-1$ under $p$. Uniform $q$ gives the logarithm of the support size as an upper bound. See [`C3b.gibbs` and `C3b.ent_le_log_card`](KatzTao/Record/Entropy.lean).

## 2. The two labels

Suppose $U$ and $V$ each determine $Z$. On each fibre of $Z$, comparison with the product of the two conditional marginals gives
$$
H(W)+H(Z)\le H(U)+H(V)
\tag{2}
$$
whenever $(U,V)$ determines $W$. Indeed $H(W)\le H(U,V)$ by the chain rule. Conversely, given two laws with the same $Z$ marginal, draw $Z$ once and sample independently on its fibre. We call this joining over $Z$. Then $H(U,V)=H(U)+H(V)-H(Z)$ by the conditional product formula. When the laws coincide the two copies are exchangeable. See [`Flow.shared`, `Flow.glue` and `Flow.Glue.ci`](KatzTao/Join.lean) and [`C3b.exists_cond_copy`](KatzTao/Record/Entropy.lean).

For now suppose that $x-y$ determines $(x,y)$ on the support. Write $\ell=H(x,y)$, and bound the entropies of $x,y,x+y,x+2y$ by $\alpha,\beta,\sigma,\tau$, respectively. Set
$$
n=2\alpha+\beta+\sigma+\tau-2\ell,\qquad q=n+\beta+\sigma-2\ell.
$$

*Lemma 1 (initial law).* There is a pair $(a,b)$ with $H(a),H(b)\le n$ and
$$
H(a,b)\ge n+\beta-q,\qquad H(a+b)=\ell,\qquad H(a-b)\le\beta.
\tag{3}
$$
It admits an attachment $(u,v)$ of law $(x,y)$ with $b=a-2v$ and $H(a,u,v)\ge n+\ell-q$. This is the construction in [`Flow.marked`](KatzTao/FourFlow.lean).

*Proof.* Join $(x,y)$ to a copy $(x',z)$ over $x+y=x'+z$. The record $R=(x,y,x',z)$ has entropy $2\ell-H(x+y)$. Put $d=x-y$ and $t'=x'+2z$. The identities
$$
\begin{aligned}
a&=d+z=t'-2y=2x-x',\\
b&=d-z=x'-2y=2x-t'
\end{aligned}
$$
give two readings of each label. The first label occurs in [Bronder, Section 4](https://github.com/Aargau/katz-tao-four-slope/blob/main/paper/katz_tao_four_slope.tex). For $a$ take $(U,V)=((y,t'),(x,x'))$ in (2). Together these variables recover $R$, so $H(a)\le\beta+\tau+2\alpha-H(R)\le n$. For $b$ take $((y,x'),(x,t'))$. The sum $a+b=2d$ recovers the original point. The difference $a-b=2z$ then completes $R$, proving (3).

Draw $(u,v)$ by joining a new point to $(a,b)$ over $v=z$. Since $b=a-2v$,
$$
H(a,u,v)=H(a,b)+\ell-H(z)\ge n+\ell-q.
$$

### The state of an edge

An edge is a coupling of two given endpoint laws of entropy at most $n$. For an edge $P=(a,c)$ write $J_P=H(a,c)$ and $S_P=H(a-c)$. Its state is the pair $(t,h)$ consisting of the cost and the deficit, defined by
$$
t=n+S_P-J_P=n-H(a\mid a-c),\qquad h=2n-J_P.
$$
Since $H(a\mid a-c)\le H(a)$ by (2), both are nonnegative and $S_P=n+t-h$. By (3) the initial edge has $t\le q$ and $h\le n-\beta+q$. Reversing it preserves (3). See [`Flow.Edge.free` and `Flow.Bridge.flip`](KatzTao/Channel.lean).

## 3. Three sides of a crossing

Let $A,B$ denote the marginal laws of the initial edge in that order. For any edge $G$, write $t_G,h_G$ for its state. If $G$ and some data $K$ together recover a record $W$, and $K$ alone determines the displacement of $G$, then (2) gives
$$
H(W)\le H(K)+J_G-S_G=H(K)+n-t_G.
\tag{4}
$$
This is [`Flow.shiftBound`](KatzTao/Channel.lean). We will use two such readings to control the costs, and a third reading for the sum of the deficits.

Choose a lower bound $l$ for $y$, a cut $r$, and a set of sums $\mathcal B$ such that
$$
x+y\in\mathcal B\ \Longrightarrow\ y>2r-l
$$
on the support. Put $\eta=\Pr(y\le r)^2\Pr(x+y\in\mathcal B)$. We may always take $\mathcal B$ empty.

*Lemma 2 (crossing).* Let $P=(a,c)$ have marginals $A,C$, where $H(c)\le n$. There are edges $I,G$ with marginals $(B,C),(A,B)$ respectively such that, writing $R_P=h_P+3q+\alpha-\beta+t_G$,
$$
\begin{aligned}
t_G&\le2t_P+2q, & 2h_G+\eta&\le R_P,\\
t_I&\le t_P+q, & h_I+h_G+\eta&\le R_P,\\
&& h_I+h_G+\eta&\le R_P-t_G+t_P+t_I.
\end{aligned}
\tag{5}
$$
The first line with $C=B$ and $\eta=0$ is the earlier [`Flow.cross`](KatzTao/Cross.lean). The first two lines give [`Flow.fork`](KatzTao/Cross.lean). The full statement is [`Flow.triangleFork`](KatzTao/Cross.lean). If $t_P\le kq$, the second line allows a charge of $(2k+2)q$ for $t_G$. In the last line $t_P+t_I$ costs at most $(2k+1)q$.

*Proof.* Join $P$ to the attachment of Lemma 1 over $a$. Copy $V=(a,c,u,v)$ over $(c,u)$, writing $(b,c,u,w)$ for the copy. Let $W$ consist of both quadruples. Write $L=H(a)$, $R=H(c)$ and $U=H(u)$. Then
$$
\begin{aligned}
H(V)&\ge J_P+n+\ell-q-L,\\
H(W)&=2H(V)-H(c,u)\ge2H(V)-R-U.
\end{aligned}
\tag{6}
$$
Set $e=a-2v$, $f=b-2w$ and take
$$
I=(e,c),\qquad G=(b,e).
$$
Both $e$ and $f$ have law $B$. By exchangeability $(a,f)$ has the law of $G$.

### Reading the displacements

For $I$ only one quadruple is needed. The data $(a-c,u,v)$ give $e-c=(a-c)-2v$ and together with $I$ recover $V$. By (4),
$$
H(V)\le S_P+\ell+n-t_I.
$$
Comparing with (6) gives $t_I\le t_P+q+L-n$.

For $G$ read $(a-c,b-c,u,v,w)$. These data give $b-e=(b-c)-(a-c)+2v$. With $b$ we recover $c$ and then $a$. The two attached points share $u$, so $H(u,v,w)\le2\ell-U$. Thus
$$
H(W)\le2S_P+2\ell-U+n-t_G,
$$
which gives $t_G\le2t_P+2q+2L+R-3n$. Now use $L,R\le n$.

### Reading the endpoints

Two observations suffice to recover $W$. Put
$$
K=(b,c,e,a-f),\qquad Z=u+w.
$$
Indeed $K$ gives $2(v+w)=b-e+a-f$. Subtracting $v+w$ from $Z$ gives $u-v$, which determines $(u,v)$. This gives $w$ and $a=e+2v$, completing the record.

After reading $(b,c)$ the decoder may charge $e$ conditionally on either letter. Since $(b,c)$ has the law of $P$, the two bounds are
$$
\begin{aligned}
H(b,c,e)&\le J_P+H(e\mid b)=J_P+J_G-L,\\
H(b,c,e)&\le J_P+H(e\mid c)=J_P+J_I-R.
\end{aligned}
$$
The remaining displacement $a-f$ costs at most $S_G$ in either case. Thus the second reading retains $I$ while still using $G$. The third reading uses all three edges. Since $(b-c,e-c)$ and $(b,e)$ both determine $b-e$ and together recover $(b,c,e)$, (2) gives
$$
\boxed{H(b,c,e)+S_G\le S_P+S_I+J_G.}
$$
Here $H(b-c)=S_P$ because $(b,c)$ has the input law. The term $S_G$ on the left pays for $a-f$, by exchangeability. Hence $H(K)\le S_P+S_I+J_G$.

### Deleting a rectangle

One event determined by $K$ is $v+w\le2r$. On it, $w\le2r-l$, so $Z$ cannot belong to $\mathcal B$. Conditional on $(c,u)$ the ordinates are independent draws from the same law. With $p=\Pr(v\le r\mid c,u)$ we get
$$
\Pr(v+w\le2r)\ge\Pr(v,w\le r)=\mathbb E p^2\ge\Pr(y\le r)^2.
$$
The product of the marginals of $K,Z$ therefore puts mass at least $\eta$ on a rectangle missed by the joint law.

For any joint law $\mu$ and product of marginals $\nu$, average $\log(\nu/\mu)\le\nu/\mu-1$ on the support of $\mu$ against $\mu$. This gives
$$
H(K)+H(Z)-H(K,Z)\ge1-\nu(\operatorname{supp}\mu).
$$
See [`Flow.copy_square` and `Flow.delete_rectangle`](KatzTao/Deletion.lean). Since $H(Z)\le\sigma$, the second reading now gives
$$
H(W)+\eta\le J_P+J_I-R+S_G+\sigma.
$$
Combining with (6) cancels $R$. Substituting $J_I=2n-h_I$ and $S_G=n+t_G-h_G$ yields
$$
h_I+h_G+\eta\le h_P+n-2\ell+2q+U+\sigma+t_G+2(L-n).
$$
Use $U\le\alpha$, $L\le n$ and $n-2\ell+\sigma=q-\beta$. The first reading replaces $h_I$ by $h_G$ and $2(L-n)$ by $L+R-2n$, giving the first line of (5).

For the third reading insert $H(W)+\eta\le S_P+S_I+J_G+\sigma$ into (6). Substituting $S_P=n+t_P-h_P$, $S_I=n+t_I-h_I$ and $J_G=2n-h_G$ gives
$$
h_I+h_G+\eta\le h_P+3q+U-\beta+t_P+t_I+2(L-n)+(R-n).
$$
This proves the last line of (5). In particular we have used the displacement of the input edge without introducing a third output.

Returning to the notation $(a,b)$ of Lemma 1, we can start at $B$ by reversing the initial edge and attaching $(-u,-v)$. The relation $a=b-2(-v)$ holds for the reversed pair of Lemma 1, and the attachment entropy is unchanged since either endpoint and $v$ determine the other. Write $\eta'$ for the loss from a cut on $(-x,-y)$. See [`Flow.Marked.reverse`](KatzTao/Tree.lean).

## 4. Two readings of a conditional copy

The midpoint count accepts two edges with a common starting law. The two displacements play different roles in the conditional copy.

*Lemma 3 (midpoint).* Let $P=(a,d)$ and $Q=(a,c)$ have the same starting law, of entropy at most $n$. Let $F=(a,e)$ be an initial edge satisfying (3) with that starting law. Suppose the states of $P,Q$ are $(t,h),(u,k)$. There are edges $I,J$, both starting with the law of $d$ and ending with the laws of $c,e$ respectively, whose states $(i,h'),(j,k')$ satisfy
$$
\begin{aligned}
i&\le t+u,\qquad j\le2t+2u+q,\\
h'+k'+\ell-n&\le h+k+t+j.
\end{aligned}
\tag{7}
$$
For the very same outputs we also have
$$
h'+k'+\ell-n\le h+k+t+u+i+q.
\tag{7a}
$$
The first assertion is [`Flow.transport`](KatzTao/Transport.lean). The simultaneous statement is [`Flow.transport_joint`](KatzTao/Transport.lean).

*Proof.* Join the inputs over $a$. With $L=H(a)$ and $R=H(c)$, the triple $V=(a,d,c)$ has entropy $J_P+J_Q-L$. Put $I=(d,c)$. The data $(a-d,a-c)$ give $d-c$ and together with $I$ recover $V$. Hence (4) gives $i\le t+u+L-n$.

Take a copy $(b,f,c)$ of $V$ over $(a-d,c)$, so $b-f=a-d$. Join the resulting pair of triples to $F$ over $a$. For the complete record $W$ we have
$$
H(W)\ge 2(J_P+J_Q-L)-S_P-R+J_F-L.
\tag{8}
$$
Put $J=(f,e)$. To bound $j$ use
$$
K=(a-d,a-c,b-c,a-e).
$$
Indeed $f-e=(b-c)-(a-c)-(a-d)+(a-e)$. Given $e$ we recover $a$, then $d,c,b,f$. Thus $H(W)\le S_P+2S_Q+\beta+n-j$ by (4). Subtracting (8) gives
$$
\begin{aligned}
j&\le n+2(S_P-J_P)+2(S_Q-J_Q)+3L+R+\beta-J_F\\
 &\le 2t+2u+q.
\end{aligned}
$$
In the last line we used $J_F\ge n+\beta-q$ and $3L+R\le4n$.

For the first estimate on the sum of the deficits, consider
$$
C=((b,c),(d,c),f-e).
$$
This determines $a+e=b+d-(f-e)$, of entropy $\ell$. Adjoining $(a,e)$ recovers $f$ and the rest of $W$. Apply (2) first to $C,F$ with common sum $a+e$, then to the two pairs sharing $c$. We get
$$
H(W)+\ell\le H(C)+J_F\le J_Q+J_I-R+S_J+J_F.
$$
In comparison with (8) both $R$ and $J_F$ cancel. Substituting $S_P=n+t-h$ and $S_J=n+j-k'$ gives
$$
h'+k'+\ell-n\le h+k+t+j+3(L-n),
$$
which proves (7).

### Counting the full sample twice

Write $U=(a,d,c,b,f)$ for the two triples before adjoining $e$, so $W=(U,e)$. Set
$$
D_0=(a,b,d,e),\qquad E_0=(a,e,f),\qquad z=f-e,\qquad w=a-e.
$$
Four applications of (2) give
$$
\begin{aligned}
H(W)+H(a,f)&\le H(U)+H(E_0),\\
H(W)+H(z,w)&\le H(D_0)+H(a-c,f-c,w),\\
H(D_0)+\ell&\le J_F+H(b,d,z),\\
H(E_0)+H(z)&\le J_J+H(z,w).
\end{aligned}
$$
For the second line, $D_0$ gives $f=b+d-a$ and the other record gives $z=(f-c)-(a-c)+w$. Together they also give $c$. The third line uses $a+e=b+d-z$. In the last line $(f,e)$ supplies $z$ and $w$ recovers $a$ once $e$ is known.

Interchanging the triples shows that $(a,f)$ and $(b,d)$ have the same law, as do $(f,c)$ and $(d,c)$. Thus $H(b,d,z)\le H(a,f)+H(z)$ and $H(f-c)=S_I$. Adding the four lines cancels the two intermediate records and gives
$$
2H(W)+\ell\le H(U)+J_F+J_J+S_Q+S_I+\beta.
$$
Both joins are conditional products, so
$$
H(W)=H(U)+J_F-L,\qquad
H(U)=2(J_P+J_Q-L)-H(a-d,c).
$$
Use $H(a-d,c)\le S_P+R$ and $J_F\ge n+\beta-q$. Writing each joint entropy and displacement entropy in terms of the states gives
$$
h'+k'+\ell-n\le h+k+t+u+i+q+4(L-n)+(R-n).
$$
This proves (7a). The difference is easiest to see after inserting the cost ceilings. The charge $t+j$ in (7) is at most $3t+2u+q$, while $t+u+i+q$ in (7a) is at most $2t+2u+q$.

## 5. Proof of Theorem 1

### Seven crossings

Write $P_k$ to indicate that $t_P\le kq$. A subscript need not be sharp. In particular the initial edge $F$ may be written $F_1$, and $q\ge0$. The two children in (5) have subscripts $k+1$ and $2k+2$. Apply both cost estimates and the last line of (5) seven times. A pair of letters records the starting and ending laws. A prime distinguishes two edges with the same subscript.
$$
\begin{array}{c|c|cc}
\text{input}&\text{loss}& I & G\\ \hline
F_1       &\eta  & I_2:BB  & G_4:AB\\
I_2       &\eta' & I_3:AB  & G_6:BA\\
I_3       &\eta  & I_4:BB  & G_8:AB\\
G_4       &\eta  & I_5:BB  & G_{10}:AB\\
I_4       &\eta' & I'_5:AB & G'_{10}:BA\\
I_5       &\eta' & I_6:AB  & G_{12}:BA\\
I'_5      &\eta  & I'_6:BB & G'_{12}:AB
\end{array}
$$
Let $L$ be the sum of the deficits of the eight unused outputs. Each internal deficit cancels once. From $h_F\le n-\beta+q$ we obtain
$$
L+4\eta+3\eta'\le n-\beta+77q+7(\alpha-\beta).
\tag{9}
$$
In units of $q$ the seven bounds for $t_P+t_I$ are $3,5,7,9,9,11,11$. Thus the coefficient is $1+7\cdot3+55=77$. Using $t_G$ throughout would give $84$.

### Pairing the leaves

Put $\delta=\ell-n$. Apply Lemma 3 to $P_i,Q_j$ with a common starting law. When this law is $B$, reverse the initial edge to supply the bridge. Drop the nonnegative deficit of the second output. By (7a) the first output $R_{i+j}$ satisfies
$$
h_R+\delta\le h_P+h_Q+(2i+2j+1)q.
$$
Write $\bar P$ for the reversed edge. The table compares the charges from (7) and (7a) in units of $q$. The last column multiplies the whole inequality. In the final three rows discard both output deficits.
$$
\begin{array}{cc|c|rr|r}
P&Q&R&3i+2j+1&2i+2j+1&\text{weight}\\ \hline
G_6&G_6&U_{12}&31&25&1\\
\bar G_8&\bar G_8&V_{16}&41&33&1\\
I_6&G_{10}&Z_{16}&39&33&2\\
I'_6&G'_{10}&R_{16}&39&33&2\\
U_{12}&V_{16}&-&69&57&1\\
G_{12}&Z_{16}&-&69&57&2\\
\bar G'_{12}&R_{16}&-&69&57&2
\end{array}
$$
Indeed $U,V$ have marginals $AA$, while $Z,R$ have marginals $BB,BA$ respectively. Each leaf contributes twice and the four intermediate deficits cancel. The weights sum to $11$. The second charge column gives $25+33+4\cdot33+5\cdot57=475$, saving $98$ against the first. Hence
$$
11(\ell-n)\le2L+475q.
$$
Combining with (9) gives $11\ell+8\eta+6\eta'\le13n+629q+14\alpha-16\beta$. Substitution of $n,q$ proves
$$
2553\ell+8\eta+6\eta'\le1298\alpha+1255\beta+1271\sigma+642\tau.
\tag{10}
$$
See [`Flow.collisionTree` and `Double.with_deletion`](KatzTao/Double.lean).

Using only (7) gives $573$ in the table and $727q$ in place of $629q$. This recovers [`Flow.triangleTree`](KatzTao/Tree.lean) and [`Triangle.with_deletion`](KatzTao/Triangle.lean),
$$
2945\ell+8\eta+6\eta'\le1494\alpha+1451\beta+1467\sigma+740\tau.
$$
If we also use the second line of (5) in place of the last, $727q$ becomes $741q$. This gives [`Flow.tree`](KatzTao/Tree.lean) and [`Ordered.four_slope`](KatzTao/Ordered.lean) via
$$
3001\ell+8\eta+6\eta'\le1522\alpha+1479\beta+1495\sigma+754\tau.
$$

### Removing the support hypothesis

For each input form $f$ let $p_f$ be its marginal mass function and $w_f$ its coefficient in (10). On each nonempty difference fibre choose a support point minimizing
$$
\sum_f w_f\bigl(-\log p_f(f(x,y))\bigr).
$$
Move the entire mass of the fibre to this point. The difference law is preserved and the mean of this expression can only decrease. Gibbs' inequality bounds each new marginal entropy by the new mean of $-\log p_f$ evaluated at that form. Thus (10) with empty deletions proves (1) for the original law. See [`C3b.pick_diff` and `C3b.selected_cost`](KatzTao/Record/Sampling.lean).

For nonempty $E$, put the uniform law on one representative of each difference. Then $\ell=\log D$. Bound the four entropies by the logarithms of the respective image sizes and exponentiate (10) with empty deletions. The weights sum to $4466$. The empty set satisfies both cardinality estimates directly.

### A strict gain for every finite scale

Take the same uniform law and write $M=M_4>1$. For each of the two variables $y,x+y$ we have the following alternative. Either its entropy is at most $\log M-1/(360M)$, or it takes exactly $M$ values, each with mass at least $7/(8M)$. Indeed, fewer than $M$ values give entropy at most $\log(M-1)$. Otherwise give one value of mass $p$ weight $9$ and all the others weight $10$. Gibbs' inequality after normalization gives
$$
H\le\log(M-1/10)+p\log(10/9)\le\log M-1/(10M)+p/9.
$$
For $p\le7/(8M)$ this gives the first alternative. Either entropy saving suffices in (10), since $M\ge2$ gives $1255/(360M)\ge4/M^3$.

In the remaining case write $l<u$ for the extreme ordinates on the transversal, and $\mathcal S,\mathcal X$ for its sets of sums and abscissas. The translates $\mathcal S-l$ and $\mathcal S-u$ each have $M$ elements and different maxima. They cannot both lie in $\mathcal X$. If $s-l\notin\mathcal X$ for some $s\in\mathcal S$, choose $r=l$ and $\mathcal B=\{s\}$. Every occurrence of $s$ has ordinate strictly greater than $l$, as required. If $s-u\notin\mathcal X$, use the reversed cut at $-u$ with sum $-s$. In either case
$$
8\eta+6\eta'\ge6\left(\frac7{8M}\right)^3\ge\frac4{M^3}.
$$
This proves the strict estimate by (10). See [`Double.strict_entropy` and `Double.strict_four`](KatzTao/Strict.lean).

## 6. The limits of the crossing rules

The original counting proofs give $2140/1223$ and $7446/4255$. In the entropy argument, keeping one edge gives $1489/851$. Keeping both outputs gives $5250/3001$, and charging all sides of the triangle gives $5152/2945$. The optimality statements below concern the indicated rules only and give no lower bound on $C_{3c}$.

### The one-edge calculation

Apply the first line of (5) twice with empty deletions, beginning with the edge in (3). The successive costs are at most $q,4q,10q$. Write $h_0,h_1,h_2$ for the respective deficits. Since $n-2\ell+\alpha+\sigma=q+\alpha-\beta$, (5) gives
$$
\begin{aligned}
h_0&\le n-\beta+q,\\
2h_1&\le h_0+7q+\alpha-\beta,\\
2h_2&\le h_1+13q+\alpha-\beta.
\end{aligned}
$$

Use the last edge in both positions of Lemma 3. Both outputs have law $B$ at each end. Their costs are bounded by $20q$ and $41q$, respectively. Write their deficits as $h_3,h_4$. Thus
$$
h_3+h_4+\ell-n\le 2h_2+(10+41)q.
$$
Use these two outputs in the indicated order, this time taking the reversed initial edge for $F$. The costs are at most $61q,123q$. As both final deficits are nonnegative,
$$
\ell-n\le h_3+h_4+(20+123)q.
$$
The coefficient $20$ here explains why the order matters. Adding the last two estimates and using the three bounds on $h_0,h_1,h_2$ gives
$$
2(\ell-n)\le2h_2+194q,\qquad
4\ell\le5n+422q+3\alpha-4\beta.
$$
Substitution of $n$ and $q$ yields
$$
1702\ell\le857\alpha+845\beta+849\sigma+427\tau.
$$
The calculation is [`Flow.iterate`](KatzTao/FourFlow.lean).

As in Section 5, choosing one representative per difference gives
$$
D^{1702}\le X^{857}Y^{845}S^{849}T^{427},\qquad D^{851}\le M_4^{1489}.
$$
These are the earlier [`Flow.weighted_four` and `Flow.four_slope`](KatzTao/Exponents.lean). The same selection argument gives [`Flow.weighted_entropy`](KatzTao/Exponents.lean).

### The two systems of rules

We specify the numerical information retained in the equal-bound case $\alpha=\beta=\sigma=\tau=m$. Put $n=5m-2\ell$ and $q=7m-4\ell$. A *model* consists of real $m\ge0,\ell$ and a set of states $(t,h)\in\mathbb R^2$. Require $h\ge0$ for every state and at least one state with $t\le q$, $h\le n-m+q$. Each state must admit a successor as in the first line of (5) with zero deletion, so
$$
t'\le2t+2q,\qquad 2h'\le h+3q+t'.
$$
Every ordered pair of states, including two copies of the same state, must admit both outputs of (7). We reserve (7a) for the final model of this section. The rules impose no restrictions on reuse or on the compatibility of marginals.

In the *enlarged model* all states lie in $[0,n]^2$. Require closure under increasing either coordinate within the square, taking convex combinations and forming
$$
(t,h),(u,k)\longmapsto(\min(t+u,n),\min(h,k)).
$$
For $t\ge0$ the maximum
$$
z(t)=\max\{n+a-h:(a,h)\text{ is a state},\ a\le t\}
$$
must exist. It represents the logarithmic count of popular displacements. Require $z$ to be nondecreasing, $0\le z(t)\le\min(n+t,2n)$, and, for all $t,u\ge0$,
$$
\begin{aligned}
z(q)&\ge m,\qquad 2z(4q)\ge2\ell-m-3q,\\
2z(2t+2q)&\ge z(t)+n-3q-t,\\
z(t+u)+z(2t+2u+q)&\ge z(t)+z(u)+2m-\ell-2t-u-q.
\end{aligned}
\tag{11}
$$

*Theorem 2.* In either class, $\ell\le r m$ holds in every model if and only if $r\ge1489/851$. See [`Barrier.optimal`](KatzTao/Barrier.lean) and [`Barrier.optimal_full`](KatzTao/Closure.lean).

*Proof.* The preceding calculation of $1489/851$ uses just the first set of rules, giving $851\ell\le1489m$ by [`Barrier.bound`](KatzTao/Barrier.lean). For the converse take
$$
(m,\ell,n,q)=(851,1489,1277,1).
$$
Define $F$ by linear interpolation through the following points and set $F(t)=0$ for $t\ge61$.
$$
\begin{array}{c|rrrrrrr}
t&0&1&4&10&20&41&61\\ \hline
F(t)&1277&427&217&115&66&3&0
\end{array}
$$
Write $c(t)=\min(t,1277)$. Take exactly the states $0\le t\le1277$, $F(t)\le h\le1277$. The successive slopes of $F$ are $-850,-70,-17,-49/10,-3,-3/20,0$, so $F$ is convex and nonincreasing. This proves the weakening and mixture conditions. Since $c(t+u)\ge\max(t,u)$ for input costs in the square, the concatenation condition follows too. The initial state is $(1,427)$.

### Verification of the model

For each output with cost bounded by $v$ take the state $(c(v),F(v))$. It suffices to verify
$$
\begin{aligned}
2F(2t+2)&\le F(t)+3+c(2t+2),\\
F(t+u)+F(2t+2u+1)+212
&\le F(t)+F(u)+t+c(2t+2u+1).
\end{aligned}
\tag{12}
$$
On each interval between consecutive knots, the right side minus the left side of the first inequality is concave. For the second it is concave on each product of two such intervals. Indeed the input terms are affine there, while each remaining term is a translate or rescaling of $-F$ or $c$ with a positive coefficient. Thus minima occur at vertices. To include the unbounded intervals, observe that once either variable reaches $61$, increasing it further cannot decrease the slack. The first slack, in order of increasing $t$ at the knots, is
$$
568,\quad0,\quad0,\quad20,\quad1053/10,\quad90,\quad127.
$$
For the second slack we give the full calculation. The entry in row $t$ and column $u$ is twenty times the right side minus twenty times the left side.
$$
\begin{array}{r|rrrrrrr}
t\backslash u&0&1&4&10&20&41&61\\ \hline
0&12780&15620&18840&20460&22060&22960&23760\\
1&15640&1820&2678&3738&5186&6023&6820\\
4&18920&2738&266&372&1364&2012&2800\\
10&20660&3918&492&0&80&350&1120\\
20&22460&5566&1684&280&300&0&740\\
41&23780&6823&2752&970&420&0&740\\
61&24980&8020&3940&2140&1560&1140&1880
\end{array}
$$
For example at $(t,u)=(20,41)$ the second inequality reads $212\le66+3+20+123$. This proves (12). The equivalent supporting-line checks are [`Barrier.cLine` and `Barrier.pLine`](KatzTao/Barrier.lean).

The maximum defining $z(t)$ is attained at $(c(t),F(t))$, so $z(t)=1277+c(t)-F(t)$. Its monotonicity and size bounds follow at once. We have $z(1)=851$ and $z(4)=1064$, giving the first line of (11). Put $v=2t+2$ and $w=2t+2u+1$. On inserting this $z$ in the two remaining inequalities of (11), the respective slacks are the two slacks in (12) plus
$$
c(v)+t-c(t),\qquad c(t+u)+t-c(t)+u-c(u).
$$
Both are nonnegative. This verifies [`Barrier.counts` and `Barrier.full`](KatzTao/Closure.lean), completing the proof.

### The inequality outside the closure

Set all four entropy bounds equal to $m$. Apply the second line of (5) to the initial edge and discard $\eta$. Since $t_F\le q$ and $h_F\le n-m+q$, [`Flow.seed_split`](KatzTao/Tree.lean) gives two states satisfying
$$
t_I\le2q,\qquad t_G\le4q,\qquad h_I+h_G\le n-m+8q.
$$
At the model above the right side is $434$. The supporting line $F(t)\ge497-70t$ forces $h_I\ge357$ and $h_G\ge217$, with sum at least $574$. Thus even the first application, before any ordered deletion, gives a constraint absent from the enlarged model. This is [`Barrier.no_split` and `Barrier.independent`](KatzTao/Tree.lean).

The same model has $3001\ell-5250m=739$. Thus even the intermediate bound escapes the old closure. In the notation of [`Barrier.beyond`](KatzTao/Tree.lean),
$$
\neg\Bigl(\forall m,\ell,n,q,R,z,\quad
\operatorname{Closure}(m,\ell,n,q,R,z)\ \Longrightarrow\
3001\ell\le5250m\Bigr).
$$
Here $R$ is the relation of allowed states. The two-output argument in Section 5 proves the inequality for projection data.

### The sharp exponent for the ordered crossing rules

Keep the enlarged model, including (11). At each state $(a,d)$ require two simultaneous outputs $(i,u),(j,v)$ satisfying
$$
\begin{aligned}
i&\le a+q, & j&\le2a+2q,\\
u+v+\varepsilon&\le d+3q+j, & 2v+\varepsilon&\le d+3q+j,\\
u+v+\varepsilon&\le d+3q+a+i.
\end{aligned}
$$
These are the three lines of (5) at equal input bounds. Every [cut loss](KatzTao/Triangle.lean) is in $[0,1]$. We first fix a credit $\varepsilon$ in this interval.

*Optimality theorem.* There exists a constant $K$ such that $\ell\le rm+K$ in every such model if and only if $r\ge5152/2945$. The equivalence persists if the same model must allow every credit in $[0,1]$, so one may choose it afresh at each crossing. See [`Barrier.Triangle.optimal` and `simultaneous`](KatzTao/Model.lean).

*Proof.* Using only (7) at the seven pairings in Section 5 gives $2945\ell+14\varepsilon\le5152m$ by [`Barrier.Triangle.bound`](KatzTao/Limit.lean). To see sharpness take any real $c\ge1$ and put
$$
(m,\ell,n,q)=(5890c-2,10304c-5,8842c,14c+6).
$$
Interpolate $F$ linearly between the following knots and continue it by zero.
$$
\begin{array}{c|rrrrrrrrrrrr}
x&0&1&2&3&4&5&6&8&10&12&14&313/14\\ \hline
F(x)&8842&2966&2002&1441&1048&795&673&533&421&318&234&0
\end{array}
$$
Set $f(a)=cF(a/(14c))$ and $C(a)=\min(a,n)$. Allow precisely the states in $[0,n]^2$ with $d\ge f(a)$. Convexity and monotonicity give mixtures, weakening and concatenation as before. The initial state is $(14c,2966c)$ and $z(a)=n+C(a)-f(a)$ for $a\ge0$.

For an output with nominal cost $w$ take $(C(w),f(w))$. Use nominal costs $a+14c,2a+28c$ for the crossing and $a+b,2a+2b+14c$ for the midpoint rule on inputs of costs $a,b$. Before truncation the two checks, in units $x=a/(14c), y=b/(14c)$, are
$$
\begin{aligned}
F(x+1)+F(2x+2)&\le F(x)+56+28x,\\
F(x+y)+F(2x+2y+1)+1462&\le F(x)+F(y)+42x+28y+14.
\end{aligned}
$$
The first inequality bounds the sum of the two new deficits. It also bounds twice the second deficit since $F$ decreases. For the midpoint rule use $\ell-n=1462c-5$. The extra $6$ in $q$ absorbs any credit up to one.

The [affine inequalities](KatzTao/Limit.lean) follow by writing $F$ as the maximum of zero and the eleven extended line segments. For each pair of output lines, bound the input values below by their supporting lines. The Lean proofs `crossing` and `pairing` check all such inequalities for nonnegative inputs. If the larger nominal cost exceeds $n$, its deficit is zero and the smaller output deficit is at most the first input deficit. This proves the truncated bounds since $n\ge1462c$. The [remaining checks](KatzTao/Model.lean) use these same bounds for (11), with $C(a)\le a$ and $C(b)\le b$.

Finally $\ell-rm=(10304-5890r)c+2r-5$ is unbounded as $c$ grows whenever $r<5152/2945$. The example consists of scalar states. It gives no lower bound on $C_{3c}$.

### Both estimates on the same outputs

Keep all the ordered crossing rules for every credit in $[0,1]$. When pairing two states, require the same outputs in (7) and (7a). Then $\ell\le rm+K$ holds for some uniform $K$ exactly when $r\ge4466/2553$. This remains true after imposing the individual information inequalities described below. See [`Barrier.Joint.optimal`](KatzTao/JointBarrier.lean).

*Proof.* The calculation in Section 5 gives $2553\ell+14\varepsilon\le4466m$. Conversely, let $c\ge1$ and put
$$
(m,\ell,n,q)=(5106c-2,8932c-5,7666c,14c+6).
$$
Use the same definitions of $f,C,z$ and the same nominal costs as above, with this new polygonal boundary, again continued by zero.
$$
\begin{array}{c|rrrrrrrrrr}
x&0&1&2&3&4&5&6&11&12&313/14\\ \hline
F(x)&7666&2574&1750&1259&908&697&603&323&290&0
\end{array}
$$
The seed is $(14c,2574c)$. The two checks before truncation become
$$
\begin{aligned}
F(x+1)+F(2x+2)&\le F(x)+56+28x,\\
F(x+y)+F(2x+2y+1)+1266&\le F(x)+F(y)+28(x+y)+14.
\end{aligned}
$$
The second line uses $\ell-n=1266c-5$ and implies the earlier pairing test with $42x+28y$ in place of $28(x+y)$. The [affine checks](KatzTao/JointBarrier.lean) compare the ten supporting functions, including zero, for each output. Once the larger cost reaches $n$ its deficit vanishes. If the smaller cost also reaches $n$, both deficits vanish. Otherwise the smaller cost is unchanged in (7a). This gives both estimates after truncation. The other closure checks follow as in the preceding model. Now $\ell-rm=(8932-5106r)c+2r-5$ tends to infinity whenever $r<4466/2553$.

For clarity, a local test means a homogeneous linear inequality valid for every four-label record in which any two labels determine the record. All joint entropies of two or more labels then equal the record entropy. The four marginal entropies followed by that entropy are tested separately for the input, the bridge and each edge of state $(a,d)$, at
$$
(m,m,m,m,\ell),\qquad (n,n,\ell,m,n+m-q),\qquad
(n,n,2n-d,n+a-d,2n-d).
$$
[`Barrier.Local.lift`](KatzTao/Local.lean) verifies these tests whenever the enlarged model satisfies $5m\le3\ell$, as here. Its elementary examples use a uniform point of $\mathbb F_3^2$ and the four labels $X,Y,X+Y,X+2Y$. Replacing one or two labels by the point itself, or taking repeated and constant labels, supplies the other tests in the proof. The previous model also passes them. The extra constraint (7a) links several records through a common draw.

## 7. Three projections (3b)

Let $G$ be an abelian group and $E\subseteq G^2$ finite. Keep the notation $X,Y,S,D$ and put $M=\max(X,Y,S)$. Define
$$
p=\frac{5435582}{2985125},\qquad
\gamma=\frac{623574}{2985125},\qquad p_0=1.820887.
$$

*Three-projection bound.* With no hypothesis on a fourth projection,
$$
D^{48908630875}\le M^{89057199778},\qquad
C_{3b}\le\frac{89057199778}{48908630875}<\frac{516329538}{283559003}<p.
$$
For any finitely supported joint law in an abelian group,
$$
48908630875H(x-y)\le33576995789\bigl(H(x)+H(y)\bigr)+21903208200H(x+y).
$$
See [`C3b.Cuts.weighted_entropy_inequality` and `c_all_abelian_upper_bound`](KatzTao/Next.lean).

*Proof.* The seven points in Appendix B give two quadruples of observations. Keep $E_3$ on the first quadruple. On the second, $(d,u,o,a)$, we use a four-variable inequality with coefficients $(k,i,j,r)$ as defined in Appendix A. Two operations preserve validity. Write $L_n$ for $n$ successive one-copy steps and $R$ for the three-copy exchange. Starting with $E_{15}$, the successive coefficients are
$$
\begin{aligned}
(15,119,119,1)&\xrightarrow{R,\ L_{11}} (1910,14658,14118,137)\\
&\xrightarrow{R,\ L_{37}} (656464,13484345,13417525,16439).
\end{aligned}
$$
The exchange can produce a nonintegral ratio $k/r$. The [seven-vertex calculation](KatzTao/Record/Certificate.lean) works at this fractional ratio. Under a common entropy bound the resulting numerator and denominator are
$$
5846k+6344j+6006r,\qquad 3211k+3484j+3289r.
$$
The coefficient $i$ affects the admissible weights but drops out of both totals. Appendix B gives the individual weights. Substitution gives, on a difference transversal,
$$
\begin{aligned}
48908630875 H(x,y)\le{}&33577438546 H(x)+33576553032 H(y)\\
 &+21903208200 H(x+y).
\end{aligned}
$$
Average with the inequality for $(y,x)$, then select one point per difference as in Section 5. This proves the entropy assertion. For the cardinality bound use the uniform law on a transversal when $D>0$. The empty graph is immediate.

Starting instead with Zhang–Yeung, $L_{14}$ gives $(15,120,120,1)$. Applying $R,L_{11},R,L_{37}$ in that order yields $(661296,13583600,13516288,16560)$. For common input bound $m$ on a transversal, [`C3b.Cuts.zy_bound`](KatzTao/Next.lean) gives $769822417 H(x,y)\le1401761357m$. The [integer comparisons](KatzTao/Next.lean) give
$$
\frac{89057199778}{48908630875}<\frac{1401761357}{769822417}<\frac{516329538}{283559003}.
$$

The first fraction is approximately $1.820889241525$ and the last $1.820889241877$.

### The earlier change of two coefficients

The preceding estimate was
$$
D^{283559003}\le M^{516329538},\qquad
C_{3b}\le\frac{516329538}{283559003}<p.
$$
The graph bound holds in every abelian group, including for the empty graph. The corresponding inequality for any finitely supported joint law is
$$
283559003H(x-y)\le194670349\bigl(H(x)+H(y)\bigr)+126988840H(x+y).
$$
See [`C3b.Tilt.weighted_entropy_inequality` and `c_all_abelian_upper_bound`](KatzTao/ThreeImproved.lean).

The [comparison](KatzTao/ThreeImproved.lean) with the [provisional fraction](https://github.com/teorth/optimizationproblems/blob/main/constants/3b.md) uses $5435582\cdot283559003-516329538\cdot2985125=522496$.

*Proof.* Use the seven points of Appendix B. The only change to the inequalities used in the certificate is to replace $E_{40}(d,u,o,a)$ by $T_{40}(d,u,o,a)$, where $T_k$ is defined in Appendix A. The new inequality increases the weight of one conditional mutual information to reduce the weight of another. Reweighting the rows as in Appendix B gives, on a difference transversal,
$$
\begin{aligned}
850677009H(x,y)\le{}&584018742H(x)+584003352H(y)\\
 &+380966520H(x+y).
\end{aligned}
$$
Add the inequality with $x,y$ interchanged and divide by six. The support condition is preserved since the difference changes sign. Selecting one point in each difference fibre as in Section 5 now gives the stated entropy bound. Take the uniform law on a transversal to obtain the graph bound for $D>0$. The case $D=0$ is immediate.

### Finite estimates at the exponent $p$

The previous certificate remains useful at small scales. It gives the following estimate at $p$, with a correction large enough to reach $p_0$ on the indicated range.

*Theorem 3.* If $E$ is nonempty, put $U=M^p$ and $r=M^2/U$. Then
$$
D+\gamma M(\log r-1+1/r)\le U.
\tag{13}
$$
The correction is positive for $M>1$. For every integer $N$ with $M\le N\le65536$, including the case $E=\varnothing$, one has $D\le N^{p_0}$. See [`Three.three_slope` and `Three.saving_pos`](KatzTao/Three.lean) and [`Three.bounded`](KatzTao/Range.lean).

The starting point is a seven-vertex entropy inequality from the [C3bRecord certificate](https://github.com/Dimweaker/c3b-katz-tao-5435582-2985125/tree/f1fde600a40895638dd1fa5d4051adcf8f8f33b1). We retain one joint entropy that would otherwise be bounded by the sum of its marginal entropies.

*Lemma 4 (pair inequality).* Suppose $x-y$ determines $(x,y)$ and let $z$ be a conditionally independent copy of $y$ given $x$. Then
$$
\begin{aligned}
2985125H(x,y)\le{}&2049390H(x)+802188H(y)\\
&+1336856H(x+y)+623574H(y,z).
\end{aligned}
\tag{14}
$$
The proof of [`C3b.certificate_pair`](KatzTao/Record/Certificate.lean) is given in the appendix.

*Lemma 5 (diagonal mass).* Choose one point for each difference and let $(x,y)$ be uniform on the resulting set. Let $A$ count its occupied abscissas. With $z$ as in Lemma 4,
$$
\Pr(y=z)=A/D,\qquad
H(y,z)\le2\log M+\frac{r-1}{M}-\frac AD\log r.
\tag{15}
$$
See [`Three.diagonal` and `Three.discount`](KatzTao/Diagonal.lean).

*Proof.* A row with $k$ points has probability $k/D$ and conditional probability $1/k$ of equality. Each occupied row therefore contributes $1/D$. Give the diagonal cells of the square of the ordinate set weight $r$ and the other cells weight one. Since $r\ge1$, the sum of weights is at most $M^2+(r-1)M$. Gibbs' inequality applied after normalization gives the second assertion, using $\log(1+s)\le s$.

*Proof of (13).* First, $H(y,z)\le2\log M$ in (14) gives $D\le U$. Now insert (15), use $H(x)\le\log A$, and multiply by $D/2985125$. With $\lambda=2049390/2985125$ we obtain
$$
D\log(U/D)\ge\lambda D\log(M/A)+\gamma\left(A\log r-\frac{D(r-1)}M\right).
\tag{16}
$$

### From the logarithmic estimate to a power

We have $\log r\le r\le U/M$ since $p\ge3/2$. If $2D\le U$, then $\gamma M\log r\le U/2$, which suffices. Otherwise
$$
(M-A)\log r\le U(1-A/M)\le2D\log(M/A).
$$
Since $\lambda\ge2\gamma$, the first term in (16) pays for replacing $A$ by $M$ in $A\log r$. Furthermore,
$$
D(r-1)/M\le U(r-1)/M=M(1-1/r),\qquad
D\log(U/D)\le U-D.
$$
This proves (13), as in [`Three.graph`](KatzTao/Three.lean). Strict positivity follows from $\log(1/r)<1/r-1$ when $r>1$. The exponent on the right of (13) remains $p$.

*Lemma 6 (finite range).* If $2\le M\le65536$, then $M^p-M^{p_0}\le\gamma M(\log r-1+1/r)$. This is the numerical estimate in [`Three.bounded`](KatzTao/Range.lean), where the private lemmas are `reduction` and `improve`.

*Proof.* Write $t=(2-p)\log M$ and $\eta=(p-p_0)/(\gamma(2-p))$. Since $1-e^{-s}\le s$ for $s\ge0$, it suffices to prove
$$
\eta M^{p-1}\le\frac{t-1+e^{-t}}t.
\tag{17}
$$
The table gives a bound $M\le a$, an upper bound $b$ for $M^{p-1}$ and a lower bound $L$ for the right side of (17).
$$
\begin{array}{l|rrl}
\text{range}&a&b&L\\ \hline
t\le1&512&256&0.03\\
t>1,\ M\le32768&32768&5300&1/3\\
M>32768&65536&9050&32/37-22/(37\cdot1.86)
\end{array}
$$
Indeed $\log 2>0.693$ by the first three terms of $2\sum_{j\ge0}3^{-2j-1}/(2j+1)$, obtained by integrating the geometric series. Thus $t>0.12$, and $M\ge512$ implies $t>1$. The bounds on $b$ follow from $28(p-1)\le23$ and $a^{23}\le b^{28}$ in each row.

For $t\le1$, use $e^{-t}\ge(1-t/2)^2$. For $t>1$, the tangent at $1$ gives $e^{-t}\ge(2-t)/3$ when $t\le2$, and the same bound is trivial thereafter. Finally $M>32768$ implies $t>1.86$. The tangent at $2$ gives $e^{-t}\ge(3-t)/7.4$ up to $3$ and the bound persists thereafter. Here $e<2.72$ follows by summing through $1/5!$ and bounding the tail by $(1/6!)/(1-1/7)$. These estimates give the stated $L$. Direct multiplication yields $\eta<0.00006$ and $0.00006b<L$ in each row.

Combining Lemma 6 with (13) proves the finite-range assertion for $M\ge2$ by monotonicity. For $M\le1$ use $D\le XY$.

## 8. Three real projections (3b)

*With a fourth projection.* Let $E\subseteq\mathbb R^2$ be finite and $M\ge\max(X,Y,S)$ an integer. If $T^{250}\le M^{321}$, then
$$
D^{736250}\le M^{1340540}.
$$
Indeed the triangle bound in Section 5 gives $D^{2945}\le M^{4412}T^{740}$. Raise this to the power $250$ and use the hypothesis. The [conditional exponent](KatzTao/Triangle.lean) improves on [$1366034/750250$](KatzTao/TripleBound.lean) under the same hypothesis. The [exact comparison](KatzTao/Triangle.lean) is with $516329538/283559003$.

### Missing triples without a fourth projection

Keep $p,\gamma,U,r$ from Section 7 and put $\rho=267387/2985125$. Let $N$ be the number of distinct triples $(c,s,b')$ for which there exist $a,b,a',z$ with
$$
(a,b),(a,c),(a',b'),(a',z)\in E,\qquad s=a+b,\qquad s-c=a'+b'-z.
$$
Take $M=\max(X,Y,S)$. At the exponent $516329538/283559003$ we have
$$
D^{283559003}\le X^{194672914}Y^{143869246}S^{101589571}N^{25399269}.
$$
For $M>1$ the right side is at most
$$
M^{440131731}(M^3+1-M)^{25399269}<M^{516329538}.
$$
See [`Ordered.tilted_power` and `strict_tilted`](KatzTao/ThreeImproved.lean). We first explain the argument with the previous weights, which also retain the diagonal correction. They give
$$
D^{2985125}\le X^{2049390}Y^{1514562}S^{1069469}N^{267387}.
$$
For $E$ nonempty we also have
$$
D+\gamma M(\log r-1+1/r)+\rho D(1-N/M^3)\le U,
\qquad N+M\le M^3+1.
$$
Thus the second correction is positive whenever $M>1$. See [`Ordered.three_power` and `Ordered.three_slope`](KatzTao/TripleBound.lean).

*Proof.* The power inequality is immediate for the empty set. Otherwise choose a uniform difference transversal as in Section 7. Draw $(a,b)$ from it, then draw $c$ as a copy of $b$ over $a$. Write $s=a+b$, $q=s-c$. Omit rows 8 and 11 of Appendix B, each of weight $267387$, from the sum giving (14). This leaves [`C3b.certificate_join`](KatzTao/Record/Certificate.lean),
$$
\begin{aligned}
2985125\log D\le{}&2049390H(a)+267414H(b)+1069469H(s)\\
&+623574H(b,c)+267387J,\\
J={}&H(c,s)+H(q,b)-H(q).
\end{aligned}
$$
Indeed the two omitted rows sum before weighting to $2H(b)+H(s)-J$. Join $(c,s)$ and $(q,b')$ over $q$, where $(q,b')$ has the law of $(q,b)$. Since $q$ is determined by $(c,s)$, the entropy of $(c,s,b')$ is exactly $J$. Its support lies among the $N$ triples, so $J\le\log N$ by [`Ordered.join_box`](KatzTao/Box.lean). Using $H(b,c)\le2\log Y$ gives the power bound.

To keep both corrections, use (15) and $\log N\le3\log M-(1-N/M^3)$ instead. This adds $\rho D(1-N/M^3)$ to the right side of (16). For $2D>U$ the argument following (16) applies unchanged. For $2D\le U$, the left side of the asserted finite bound is at most $(1+\rho)U/2+\gamma U\le U$.

It remains to count the missing triples. If $Y<M$ or $S<M$, then $N\le(M-1)M^2$ suffices. Otherwise take $Y=S=M$, with $M>1$ since $M=1$ is immediate. Let $c_-,c_+$ be the extreme ordinates and $s_-,s_+$ the extreme sums. At $(c,s)=(c_+,s_-)$, the value $s-c$ is minimal, so $z=c_+$ and $a'+b'=s_-$. Since $(a',z)\in E$, we have $a'\le s_+-c_+$. At $(c_-,s_+)$ we get $a'+b'=s_+$ and $a'\ge s_+-c_+$ because $b'\le c_+$. At either corner $a'$ determines $b'$. The two ranges share at most one abscissa, giving at most $X+1\le M+1$ choices across the two corners together. This deletes at least $M-1$ of the $M^3$ possible triples, as in [`Ordered.corners`](KatzTao/Box.lean). This proves the earlier finite estimate at $p$.

For the tilted bound, omit the same rows of weight $76197807$ each. By [`C3b.Tilt.certificate_join`](KatzTao/Record/Certificate.lean),
$$
\begin{aligned}
850677009\log D\le{}&584018742H(a)+76205502H(b)+304768713H(s)\\
 &+177701118H(b,c)+76197807J.
\end{aligned}
$$
Use $H(b,c)\le2\log Y$ and $J\le\log N$, then divide by three and exponentiate. The corner count gives strictness.

## 9. Integer sumsets (3a, 3d and 3e)

For nonempty finite $A,B,C\subset\mathbb Z$ write $a,b,c$ for their sizes, $D=|A-B|$ and $S=|A+B|$. Then
$$
ab+(D+c)(c-1)\le |A+C|\,|B+C|.
$$
Intervals give equality for every triple of positive sizes. See [`Integer.triangle` and `Integer.sharp`](KatzTao/Integer.lean).

*Proof.* Put $u=\min C$. Keep all $ab$ pairs $(x+u,y+u)$ with $x\in A,y\in B$. For each $d\in A-B$ let $y_d$ be the largest $y\in B$ with $d+y\in A$. For each $v\in C$ larger than $u$ keep
$$
(d+y_d+v,y_d+v).
$$
Its second coordinate exceeds those of all the first pairs of difference $d$, and from the pair we read $d$ and then $v$. This adds $D(c-1)$ pairs. For each $v<w$ in $C$ take also
$$
(\min A+v,\max B+w),\qquad(\max A+w,\min B+v).
$$
Their differences lie strictly below and above the range of $A-B$, respectively. Both readings determine $v,w$, adding $c(c-1)$ pairs. For intervals both sides equal $(a+c-1)(b+c-1)$.

Putting $C=B$ and using Plünnecke's inequality $a|B+B|\le S^2$ gives [`Integer.small_sum`](KatzTao/Integer.lean),
$$
a\bigl(ab+(D+b)(b-1)\bigr)\le S^3.
$$
If $S\le Ka$ for a positive integer $K$, [`Integer.window`](KatzTao/Integer.lean) gives
$$
D>KS^{162/125}\quad\Longrightarrow\quad S^{37}<b^{125}<S^{88}.
$$
In fact $D\le ab\le Sb$ gives the first inequality. The triangle estimate implies $Db\le S|B+B|$ since $D\le ab$, so $Db\le S^3/a\le KS^2$ gives the second. The finite correction is unnecessary for this implication. We can improve the lower endpoint by counting fivefold sums.

### Growth and fivefold sums

Write $kB$ for the sumset of $k$ copies of $B$. For $k\ge1$ we have
$$
a^{k-1}(|kB|+a-1)\le S^k,\qquad D^{10}\le S^{10}b^5|5B|.
$$
For the [growth estimate](KatzTao/OrderedGrowth.lean), choose a nonempty $R\subseteq A$ minimizing $|R+B|/|R|$. Write $r=|R|$. Petridis's inequality gives $|R+kB|\le r(S/a)^k$. Ordering the summands gives $|R+kB|\ge r+|kB|-1$. Thus $|kB|-1\le r((S/a)^k-1)\le a((S/a)^k-1)$, as required.

For the [second bound](KatzTao/Fivefold.lean) take a uniform difference transversal $(X,Y)$ and put $d=\log D$, $x=H(X)$, $s=\log S$. We use the partial sums argument of [Tomar, Section 4.1, following Kleinwaks](https://hexagonmath.org/pdf/2611.00469v1#page=8). Let $Z$ be a sum of ordinates independent of $(X,Y)$ with $H(Z)\ge L$ and $H(X+Z)\le U$. The pair $(X+Z,Z+Y)$ reveals $X-Y$, hence $X,Y,Z$. Therefore $H(Z+Y)\ge L+d-U$.

Draw $Y'$ as a copy of $Y$ over $Z$. The sum $Z+Y'$ has the law of $Z+Y$ and is independent of $(X,Y)$. Apply (2) to $(X+Z,Y')$ and $(X+Y',Z)$ with common sum $X+Z+Y'$. Independence gives
$$
H(X+Z+Y')+x\le H(X+Z)+H(X+Y')\le U+s.
$$
Starting at $Z=0$, iterate $(L,U)\mapsto(L+d-U,U+s-x)$ five times from $(0,x)$. This gives $\log|5B|\ge5d-10s+5x$. Use $x\ge d-\log b$ to finish.

Combining the two inequalities with $k=5$ gives
$$
a^4\bigl(D^{10}+(a-1)S^{10}b^5\bigr)\le S^{15}b^5.
$$
Thus $S\le Ka$ implies $D^{10}\le K^4 S^{11}b^5$. Together with the earlier upper endpoint this gives [`Integer.refined_window`](KatzTao/Window.lean),
$$
D>KS^{162/125}\quad\Longrightarrow\quad S^{49}<b^{125}<S^{88}.
$$
The middle range remains open here. This gives no new unrestricted exponent for 3a.

### Two finite corrections

Now put $S=|A+A|$ and $D=|A-A|$. Taking $B=-A$ and $k=2$ in the growth estimate gives [`Integer.normalized`](KatzTao/OrderedGrowth.lean) for 3d,
$$
a(S+a-1)\le D^2.
$$
For 3e, suppose $a>1$. The $a$ diagonal pairs give only one difference, so $D+a\le a^2+1$. The triangle inequality with all three sets equal gives $a^2+(D+a)(a-1)\le S^2$. Together these imply $D(a+1)\le S^2$ since $2D\le2a^2-2a+2\le2a^2-a$. Also $D+3a\le(a+1)^2$. Squaring the preceding estimate gives [`Integer.unnormalized`](KatzTao/OrderedGrowth.lean),
$$
D^2(D+3a)\le S^4.
$$
The two corrections are strict for $a>1$ at the exponents $2$ and $4/3$, respectively.

The middle range in the two-set question remains open here.

## 10. Six projections

Let $E$ be a finite subset of $V\times V$ for a real vector space $V$. Let $b,s$ be nonzero real numbers. If the six forms
$$
x,\quad y,\quad (1-b)x-y,\quad (1+b)x-y,\quad bx+sy,\quad bx-sy
$$
each take at most $M$ values, the number $D$ of differences satisfies
$$
D^{44013}\le M^{77018},\qquad \frac{77018}{44013}<\frac{322306}{184183}.
$$
For $b=1$ the third form is redundant. When $b=3$ and $s=5$, the slopes are $0,\infty,1/2,-1/4,5/3,-5/3$ in the convention of [Katz and Tao, Theorem 3.3](https://arxiv.org/pdf/math/0102135#page=4). See [`Six.six_vector`, `six_slope` and `five_slope`](KatzTao/Six.lean) and the [earlier counting bound](KatzTao/Slopes.lean).

*Proof.* A linear functional separating the finitely many differences preserves $D$ and can only decrease each input count. Indeed, the excluded functionals form a finite union of proper hyperplanes. Work on the line and assume $E$ nonempty. On a uniform transversal put $d=x-y$, $X=bx$, $Z=sy$, $\ell=\log D$, $m=\log M$. Copy over $X$, writing $Z'$ for the second ordinate after scaling. The two differences in the copy have joint entropy $2\ell-H(X)\ge2\ell-m$.

The endpoints $d+Z'$ and $d-Z'$ each have two readings. For the first use $(d-X,Z'+X)$ and $(d+X,Z'-X)$. For the second use $(d-X,Z'-X)$ and $(d+X,Z'+X)$. Each pair of readings together gives $d,X,Z'$ and hence both points. Each individual reading costs at most $2m$. More generally, for each sign one may choose events in $d-X$ and $Z\pm X$ forcing $X$ onto opposite sides of a cut. If both products of event probabilities are at least $g$, the first reading for each endpoint costs at most $2m-g$ by Section 3. Empty events allow $g=0$.

By (2) each endpoint has entropy at most $n=5m-2\ell-g$. Their sum and difference recover $d,Z'$. Hence their edge satisfies (3) with $\beta=m$ and $q=n+2m-2\ell$. This is enough to use Lemma 3 in either direction.

For every edge between these endpoint laws, including equal laws, consider a bound $i(\ell-n)\le128h+u q+vt$. Apply Lemma 3 to two copies of this edge. Use the bound with coefficients $(i,u,v)$ on the first output and $(j,r,w)$ on the second. The costs are at most $2t$ and $4t+q$. Adding the bounds and using (7) gives the new coefficients
$$
\left(\frac{128+i+j}{2},\frac{128+w+u+r}{2},\frac{640+2v+4w}{2}\right).
$$
Begin with two zero triples and at each step take the most recent triple first and its predecessor second. Seven steps give $(313,5383,27200)$. On the initial edge this yields
$$
313(\ell-n)\le128(n-m+q)+32583q,\qquad
132039\ell+33152g\le231054m.
$$
Take $g=0$ and divide by three. The iteration and the more general estimate are [`Six.bridge` and `Six.entropy`](KatzTao/Six.lean).

## Appendix A. The four-variable inequalities

To give the arithmetic of (14) we first establish the two inequalities used besides submodularity. For any finite variables $A,B,C,D$ and integer $k\ge3$, put $l=k(k+1)/2-1$. In this appendix $h_{AC}$ denotes $H(A,C)$, and similarly for other lists. Define
$$
\begin{aligned}
E_k={}&-(k+1)h_A-(k+l)h_B-lh_C\\
 &+(k+l+1)(h_{AB}+h_{AC})+(k+2l)h_{BC}\\
 &-(k+2l+1)h_{ABC}+k(h_{AD}+h_{BD}-h_{ABD}-h_{CD}).
\end{aligned}
$$

*Lemma 7.* $E_k\ge0$ for every $k\ge3$. See [`C3b.e3_nonneg`, `C3b.ek_step` and `C3b.ek_nonneg`](KatzTao/Record/NonShannonCuts.lean).

*Proof.* Use binary masks for lists of variables, with $A,B,C,D$ of weights $1,2,4,8$. Write $h_i$ for the entropy indexed by mask $i$ and
$$
[i,j]=h_i+h_j-h_{i\cap j}-h_{i\cup j}\ge0
$$
where intersection and union act on the sets of bits. A copy of $V$ over $Z$ means a draw from the conditional law of $V$ given $Z$, independent of all variables constructed so far given $Z$.

For $k=3$, take $(R,S)$ a copy of $(A,D)$ over $(B,C)$, then $T$ a copy of $B$ over $(A,C,R)$, and finally $U$ a copy of $T$ over $(A,B,R)$. The new weights are $16,32,64,128$ in that order. In particular
$$
[54,15]=[85,63]=[147,127]=0.
$$
The next table consists of triples $i,j,w$. The sum of $w[i,j]$ over the table is $2E_3$.

```
  i    j    w      i    j    w      i    j    w      i    j    w
149  150    1      3   34    2    132  160    1     31   87    1
137  138    1     13   76    1     68   96    1     10   66    1
 73   74    1     63  190    1      5   33    2      9   65    1
 53   54    3    162  176    1     55  115    1     31  151    2
115  118    1    143  157    1     15   75    1     10  130    1
 67   70    2    142  156    1     54  178    1      9  129    1
 51   54    3     99  113    1     21  145    2     54  102    1
129  144    6     35   49    2     15  139    1    117  229    1
 97  112    1     38  100    1    141  149    1     55   87    4
 71   86    1     15   77    1    136  144    1     48   80    1
 37   52    3      6   68    2     75   83    2     34   66    1
 15   30    1    119  245    1     15   23   16    119  215    2
  5   20    8     14  140    1    223  247    3     48  144    1
133  164    1    148  152    1    158  182    1     34  130    1
 83  114    1     68   72    1     95  119    3    127  191    1
 67   98    1     79   91    2     31   55    1    101  165    1
 31   62   13     71   83    1     30   54   12     87  151    2
 17   48    2     70   82    1    159  215    3
```

### Checking the sum and passing from $k-1$ to $k$

To check the table, subtract $20[54,15]+6[85,63]+4[147,127]$. Replace the following masks by those immediately below them, using the equalities of marginal laws for the copies. Apply the replacements in the order of the three arrays.
$$
\begin{array}{rrrrrr}
 147&145&144&130&129&128\\ \hline
 83&81&80&66&65&64
\end{array}
\qquad
\begin{array}{rrrrrr}
 85&81&80&68&65&64\\ \hline
 23&19&18&6&3&2
\end{array}
$$
$$
\begin{array}{rrrrrrrr}
 50&48&36&34&22&20&18&16\\ \hline
 11&9&12&10&7&5&3&1
\end{array}
$$
The remaining terms are
$$
-8h_1-16h_2-10h_4+18(h_3+h_5)+26h_6-28h_7
+6(h_9+h_{10}-h_{11}-h_{12}),
$$
which is $2E_3$.

For $k\ge4$ start again with $A,B,C,D$ and take just a copy $V$ of $A$ over $(B,C)$, of weight $16$. Then
$$
\begin{aligned}
&E_k(A,B,C,D)-E_{k-1}((A,V),(B,V),(C,V),D)\\
&\quad=[25,26]+[20,24]+l([5,20]+[3,18])+(k^2-2)[15,23]\\
&\qquad +k\big([13,28]+[15,29]+[15,27]+[10,18]+[9,17]\big).
\end{aligned}
$$
To verify the identity subtract $(k^2+2k-2)[22,15]=0$ from the right side and replace masks $22,20,18,16$ by $7,5,3,1$, respectively, on both sides. Each displayed coefficient of a bracket is nonnegative. Induction proves the lemma.

### Changing two coefficients

In the mask notation define $A_0=1076/285$, $B_0=8/95$ and
$$
T_k=E_k+A_0[5,6]-B_0[3,6].
$$
We increase the coefficient of $I(A;B\mid C)$ and decrease that of $I(A;C\mid B)$. For $k\ge3$ we have $T_k\ge0$ by [`C3b.Tilt.valid`](KatzTao/Record/Tilt.lean).

*Proof.* For $k=3$ take the same copies $R,S,T,U$ as in Lemma 7, following the pattern of [Dougherty, Freiling and Zeger, Section VIII, inequality 109](https://arxiv.org/pdf/1104.3602#page=19). The next table again gives triples $i,j,w$. The sum of $w[i,j]$ over the table, plus
$$
16E_4(A,B,C,D)+4E_{22}(A,(B,T),(C,R),D),
$$
equals $570T_3$. Both additional terms are nonnegative by Lemma 7.

```
  i   j    w      i   j    w      i   j    w      i   j    w
181 182  275    149 150  275    137 138  275     37  38  550
 51  54  550    165 180  275    129 144 1650     47  62  363
 39  54  550      5  20 4858    133 164  275     87 118 3208
 23  54 3758     17  48  550     15  46  363      3  34  550
127 254  275    162 176  275    143 157  275    134 148  275
 98 112  458     35  49  550     14  28   88     38 100  458
 22  84 1188      7  69 1012     54 180  275     14 140  275
132 136  275     71  83 1100    132 160  275     68  96  458
  5  33  550     54 114  458     15  75   88     54 178  275
 21 145  550     15 139  275    142 150  275    141 149  275
 79  87   88     47  55 4858     15  23 3120    159 183  275
158 182  275     95 119 3208     30  54   88     15  39 4858
 31  87 3120     10  66   88    127 247  550     10 130  275
  9 129  275     54 102  458     52 164  275     54  86 2292
 48  80  458     34  66  458    119 215  550     48 144  275
 34 130  275    127 191  275    126 190  275     87 151  550
```

To check the identity subtract $8704[54,15]+3208[85,63]+1100[147,127]=0$. Use the same three arrays of mask replacements as before, adding $84\mapsto22$ and $69\mapsto7$ to the middle array. Both follow from the second copy.

For the induction step the calculation in Lemma 7 gives the difference of the two $T$ terms with three changes. The coefficients of $[5,20]$, $[3,18]$ and $[15,23]$ become
$$
l+A_0,\qquad l-B_0,\qquad k^2-2+A_0-B_0,
$$
respectively. All are positive for $k\ge4$. For the mask check subtract $(k^2+2k-2+A_0-B_0)[22,15]=0$ from the right side. This proves the assertion. The [Lean proof](KatzTao/Record/Tilt.lean) specializes the two general copy rules below.

### Zhang–Yeung and two copy rules

Write $I(A;B\mid C)=H(A,C)+H(B,C)-H(C)-H(A,B,C)$ and omit the condition when it is constant. For a vector $v=(k,i,j,r)$ put
$$
\begin{aligned}
\Delta&=I(A;B\mid C)+I(A;B\mid D)+I(C;D)-I(A;B),\\
P_v&=k\Delta+iI(A;B\mid C)+jI(A;C\mid B)+rI(B;C\mid A).
\end{aligned}
$$
Thus $E_k=P_{(k,l,l,1)}$. Call $v$ valid if $P_v\ge0$ for all finite laws. The [Zhang–Yeung inequality](KatzTao/Record/CopyRules.lean) says that $(1,1,1,1)$ is valid. Explicitly,
$$
I(A;B)\le 2I(A;B\mid C)+I(A;C\mid B)+I(B;C\mid A)+I(A;B\mid D)+I(C;D).
$$
Draw a copy of $C$ over $(A,B)$, of weight $16$. Sum the following eleven nonnegative brackets.
$$
\begin{aligned}
&[25,26]+[21,22]+[15,30]+[14,28]+[20,24]+[15,27]\\
&\qquad +[6,18]+[5,17]+[15,23]+[10,18]+[9,17].
\end{aligned}
$$
Subtract $3(h_{15}+h_7-h_3-h_{31})=0$ by conditional independence. Substitute $h_{16}=h_4$, $h_{17}=h_5$, $h_{18}=h_6$. The result is $P_{(1,1,1,1)}$.

For both rules assume that $v$ is valid and has nonnegative entries. The [one-copy rule](KatzTao/Record/CopyRules.lean) sends $v$ to
$$
L_1v=(k+r,i+k+r,j+k+r,r).
$$
Copy $A$ over $(B,C)$ to $V$. The difference between $P_{L_1v}$ and $P_v((A,V),(B,V),(C,V),D)$ equals
$$
\begin{aligned}
&r([25,26]+[20,24])+(i+k+r)[5,20]+(j+k+r)[3,18]\\
&\quad +(i+j+k+r)[15,23]\\
&\quad +(k+r)([13,28]+[15,29]+[15,27]+[10,18]+[9,17]).
\end{aligned}
$$
For the same mask check subtract $(i+j+3k+3r)[22,15]=0$ before replacing masks. Iterating $n$ times adds $nr$ to $k$ and $nk+n(n+1)r/2$ to each of $i,j$.

The [three-copy exchange](KatzTao/Record/Exchange.lean) requires $j\ge k+r$. Its output is
$$
Rv=(3k+3j+r,\ 7k+4i+5j+7r,\ 3k+5j+3r,\ k+j+3r).
$$
Use the copies $R,S,T,U$ of Lemma 7. Here $Rv$ denotes the transformed vector. The following table gives the difference
$$
2P_{Rv}(A,B,C,D)-4P_v(A,(B,T),(C,R),D).
$$
Each pair $a,b$ means $[a,b]$ with the indicated weight. Continuation lines retain the same weight. The condition $j\ge k+r$ makes the fourth weight nonnegative.

```
weight                 pairs
8k+4i+8j+8r            87,118 95,119
8k+4i+4r               22,84
4j+4r                  7,69
2j-2k-2r               98,112 38,100 68,96 54,114 54,102 48,80 34,66
4k+4j+4r               71,83
2k+2j+2r               37,38 51,54 39,54 17,48 3,34 35,49 5,33
                       21,145 127,247 119,215 87,151
k+j+r                  181,182 149,150 137,138 165,180 133,164
                       127,254 162,176 143,157 134,148 54,180 14,140
                       132,136 132,160 54,178 15,139 142,150 141,149
                       159,183 158,182 10,130 9,129 52,164 48,144
                       34,130 127,191 126,190
6k+6j+6r               129,144
5k+j+r                 47,62 15,46
14k+8i+10j+14r         5,20
10k+4i+10j+10r         23,54
4k                     14,28 15,75 79,87 30,54 10,66
14k+4i+14j+14r         47,55 15,39
4k+4i+8j+8r            15,23 31,87
12k+4i+4j+12r          54,86
```

To verify the table subtract the vanishing combination
$$
\begin{aligned}
&(28k+8i+24j+24r)[54,15]+(8k+4i+8j+8r)[85,63]\\
&\qquad +(4k+4j+4r)[147,127].
\end{aligned}
$$
Use the same mask replacements as for $T_3$ on both sides. Since the input inequality applies to the grouped variables, the output is valid. For example $2P_{R(22,252,252,1)}+16E_4=570T_3$, recovering the earlier calculation.

## Appendix B. The seven-vertex calculation

*Proof of Lemma 4.* Start with $(a,b)$ of law $(x,y)$. Draw $c$ as a copy of $b$ over $a$, then $d$ as a copy of $a$ over $(b,c)$. Finally draw $(u,v)$ as a copy of $(a,b)$ over $(a+b,c,d)$. Write $t=u-a$, so $v=b-t$. Each of
$$
(a,b),\ (a,c),\ (d,b),\ (d,c),\ (u,v),\ (u,c),\ (d,v)
$$
has the original law. In particular the difference at each of these seven vertices determines that pair. The pair $(b,c)$ has the law of $(y,z)$. This construction is [`C3b.exists_Q7A` and `C3b.exists_Q7ABC`](KatzTao/Record/Q7A.lean).

The distribution of $(a,b,c,d)$ is invariant under swapping $a,d$ and under swapping $b,c$. For the second symmetry, the law of $(a,b,c)$ is symmetric in $b,c$, so the conditional law used to draw $d$ is symmetric as well. The entire law is invariant under
$$
(a,b,c,d,t)\longmapsto(u,v,c,d,-t)
$$
by exchangeability at the last draw. These are [`C3b.Forms.orbitAD`, `orbitBC` and `orbitT`](KatzTao/Record/Q7A.lean).

### The integer certificate

In this table a word denotes the list of its letters, and a dash the empty list. In addition to $a,b,c,d,t,u,v$ use the following single letters for group elements.
$$
\begin{array}{llll}
e=d-t& f=a+c+t&g=a+c&h=a-d\\
i=a-b+c-d+t&j=a-b+t&k=c+d&l=b+d-t\\
m=b-c&n=c+t&o=c-t&p=a+b+d\\
q=a+b-c&r=b+d&s=a+b&w=d+t
\end{array}
$$
For lists $P,Q,Z$ write
$$
S(P,Q,Z)=H(P)+H(Q)-H(Z)-H(P,Q),\qquad M(P,Q)=H(P)-H(Q).
$$
A row marked C denotes the same expression as S, with value zero by the corresponding conditional draw. In the S rows each of $P,Q$ determines $Z$. In the M rows $P$ determines $Q$. Thus all entries are nonnegative by (2) or monotonicity. The first column gives the row number in the proof of [`C3b.certificate_pair`](KatzTao/Record/Certificate.lean), and the second is its weight. Row 7, which would charge $H(b,c)$ at $2H(b)$, is omitted.

```
 #  weight   P     Q     Z         #  weight   P     Q     Z
 0 1468325 C ab    ac    a        28   46291 S vdc   wb    vd
 1  623655 C abc   bcd   bc       29  220988 S fdg   wb    td
 2  269440 C abcd  uvcd  scd      30      27 S frg   wb    lr
 3     108 S u     b     -        31      81 S vdc   vca   vc
 4  534774 S d     s     -        32      27 S lr    fg    t
 5  133547 S u     g     -        33      27 S fr    lg    i
 6   88879 S n     u     -        34      27 S jd    td    d
 8  267387 S c     s     -        35  133653 S td    ewc   ew
 9  133653 S v     r     -        36  133653 S ejwc  wn    ewc
10  133653 S w     b     -        37   86828 S jond  wn    ond
11  267387 S q     b     -        38      27 S ij    jh    jd
12      54 S f     r     -        39   86828 S dca   dba   da
13  267387 S p     g     -        40   46291 S onv   ugs   ov
14      27 S j     t     -        41      81 S iub   oba   jm
15      27 S i     j     -        42   46291 S wcb   oba   vcb
16   87308 S td    dc    d        43      27 S iva   wba   jh
17   42108 S nd    ud    d        44   86828 S ond   udg   od
18  265388 S ds    ra    p        45  220988 S wgb   oda   fdg
19    1999 S lu    ra    p        46    2026 S qvd   ora   luc
20      54 S ub    va    j        47   46291 S honv  vcb   onv
21   46291 S nb    fa    n        48      27 S qvd   wgb   fvd
22      81 S oa    jt    ua       49  133653 M qwb   ejwc
23   88852 S udc   oa    uc       50   86828 M qwb   jonds
24    1999 S ura   oa    ua       51   86828 M qwb   jqond
25      27 S frg   oa    fg       52   46291 S hponv hvcb  honv
26  267387 S qk    cs    q        53   46291 M hpvcb hponv
27  133653 S ew    lb    e        54   86828 S jqond jonds jond
```

### Cancellation

To the weighted sum of the rows add the following two nonnegative terms from Lemma 7, with the arguments written as words.
$$
160E_3(dc,da,ud,n)+52E_{40}(d,u,o,a).
$$
Expanding gives
$$
\begin{aligned}
&2049390H(a)+802188H(b)+1336856H(s)\\
&\qquad +623574H(b,c)-2985125H(a,b).
\end{aligned}
\tag{18}
$$

We give details for reproducing the cancellation, since using rational spans for the linear forms could introduce division in $G$. Represent a letter by its five integer coefficients in the order $a,b,c,d,t$. For a word $P$ let $L(P)$ be the subgroup of $\mathbb Z^5$ generated by its letters. Enlarge this subgroup as follows. Whenever the difference of a listed vertex belongs to it, adjoin the first coordinate of that vertex. Repeat until no new coordinate can be added. Denote the result by $L^*(P)$. Every adjoined observation is determined by the original word. These are the rules [`C3b.span` and `C3b.Forms.augment`](KatzTao/Record/Q7A.lean).

For example, in row 11 the word $qb$ gives $q-b=a-c$. Hence it determines $a,c$ and has the same entropy as $abc$. In row 22 the word $oa$ gives $a-o=u-c$ and hence $u$. The word $jt$ gives $j-t=a-b$, hence $a$ and then $u$. The common word $ua$ may therefore be subtracted once.

Three steps suffice to check the cancellation.

1. For every S row verify $L(Z)\subseteq L^*(P)\cap L^*(Q)$. For every M row verify $L(Q)\subseteq L^*(P)$. Expand the rows and the two $E_k$ in entropies of words, concatenating words for joint observations.
2. Identify words having equal $L^*$. Also identify each word with its image under $(a,b,t)\mapsto(u,v,-t)$, and, when its letters have zero $t$ coefficient, under either of the two swaps above. Take the equivalence relation generated by these identifications. The swaps apply to the four-variable marginal only.
3. Sum coefficients in each class, dropping the empty word. In the order $a,b,s,bc,ab$ the nonzero totals are $2049390,802188,1336856,623574,-2985125$.

For the subgroup operations one may use integer row reduction. In each successive column use the Euclidean algorithm on rows with all preceding entries zero, retaining a positive pivot and reducing entries above it modulo the pivot. This uses only invertible integer row operations. The nonzero rows in this form are unique. Indeed the first pivot generates the projection onto the first nonzero column. The remaining rows give the reduced basis of the kernel of that projection by induction, and reduction modulo their pivots fixes the first row uniquely. The calculation yields (18), which is (14) since $s=a+b$.

### Weights for the tilted bound

With the same words and rows, still omitting row 7, multiply each displayed weight by $285$. Add the following corrections, leaving unlisted rows unchanged.
$$
\begin{array}{r|l@{\qquad}r|l}
\text{change}&\text{rows}&\text{change}&\text{rows}\\ \hline
16016&0&-17472&1\\
-7488&2,8,11,13,18,26&-14976&4\\
-3744&5,9,10,27,35,36,49&-2496&6,23,39\\
54704&16,37,44,50,51,54&-1248&17\\
-58448&21,28,40,42,47,52,53&50960&29,45
\end{array}
$$
All the resulting weights are nonnegative. The last two terms now have the form
$$
45600E_3(dc,da,ud,n)+14820T_{40}(d,u,o,a).
$$
The same cancellation in the order $a,b,s,bc,ab$ gives
$$
584018742,\quad228601116,\quad380966520,\quad177701118,\quad-850677009.
$$
This is [`C3b.Tilt.certificate_pair`](KatzTao/Record/Certificate.lean). Using $H(b,c)\le2H(b)$ changes the second coefficient to $584003352$, proving the inequality used in Section 7. Omitting rows 8 and 11 instead leaves the joint observation used in Section 8.

### Weights for the two exchanges

Suppose $v=(k,i,j,r)$ is valid, $0\le13r\le k\le j$ and $0\le i\le2j$. Keep the same words. Use the weights below in place of the original weights, with row 7 omitted as before. Row 55 means $E_3(dc,da,ud,n)$. Add $52P_v(d,u,o,a)$ as row 56.

```
weight                 rows
1535k+52i+1664j+1521r  0
669k+728j+663r         1
340k+312j+312r         2
4(k-13r)               3
578k+624j+598r         4
141k+156j+143r         5
89k+104j+143r          6
143k+156j+169r         9 10 27 35 36 49
2(k-13r)               12 20
289k+312j+299r         8 11 13 26
k-13r                  14 15 25 30 32 33 34 38 43 48
52k+52i+52j+52r        16
52j-12k                17
240k+312j+260r         18
49k+39r                19 24
89k-52i+104j+143r      21 28 40 42 47 52 53
3(k-13r)               22 31 41
88k+104j+156r          23
196k+52i+208j+208r     29 45
40k+52i+52j+52r        37 44 50 51 54
40k+104j+52r           39
50k+26r                46
4k                     55
```

The hypotheses ensure that every weight is nonnegative. In particular $104j-52i\ge0$. Performing the same cancellation and bounding $H(b,c)$ by $2H(b)$ gives [`C3b.Cuts.graph`](KatzTao/Record/Certificate.lean),
$$
\begin{aligned}
(3211k+3484j+3289r) H(a,b)
 &\le (2202k+2392j+2262r) H(a)\\
 &\quad +(2200k+2392j+2288r) H(b)\\
 &\quad +(1444k+1560j+1456r) H(s).
\end{aligned}
$$
The two final vectors in Section 7 satisfy all the hypotheses by [`C3b.Cuts.twice` and `fromZY`](KatzTao/Next.lean).
