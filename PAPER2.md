# Conditional entropy in the four-slope sum–difference problem

## 1. The problem

Let $E$ be a finite subset of the real plane. Write $X,Y,S,T,D$ for the cardinalities of its images under the maps
$$
(x,y)\longmapsto x,\quad y,\quad x+y,\quad x+2y,\quad x-y,
$$
respectively. Put $M_4=\max(X,Y,S,T)$. The constant $C_{3c}$ is the infimum of the exponents $r$ for which $D\le M_4^r$ for all such sets with $M_4>1$.

The bound $D\le XY$ disregards both sums. To use them, one can first select a single point of each difference and then count pairs of selected points with the same sum. For $E\ne\varnothing$, Cauchy–Schwarz gives at least $D^2/S$ ordered pairs. Each pair gives two labels whose midpoint is the first difference. The earlier [counting argument](PROOF.md) follows displacements between labels with many representations. Here we keep the distribution of both endpoints. This permits a second use of a label at a cost measured conditionally on the first.

*Theorem 1.* For every finite $E\subseteq\mathbb R^2$,
$$
D^{1702}\le X^{857}Y^{845}S^{849}T^{427},
\qquad D^{851}\le M_4^{1489}.
$$
In particular,
$$
C_{3c}\le\frac{1489}{851}=\frac74-\frac1{3404}.
$$
More generally, for every finitely supported joint law of real variables $x,y$,
$$
1702H(x-y)\le857H(x)+845H(y)+849H(x+y)+427H(x+2y).
\tag{1}
$$

The exponent $7/4$ is due to [Katz and Tao](https://doi.org/10.4310/MRL.1999.v6.n6.a3). Theorem 2 shows that further iteration of the two counts cannot improve the exponent. Theorem 3 concerns the problem with $x+2y$ omitted. There the gain comes from the probability of equality of two ordinates sampled in the same row.

The Lean statements of Theorem 1 are [`Flow.weighted_four`, `Flow.four_slope`, `Flow.gain` and `Flow.weighted_entropy`](KatzTao/Exponents.lean). We omit the prefix `KatzTao.` throughout. Names beginning with `C3b.` belong to the [entropy library](KatzTao/Record).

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
It admits an attachment $(u,v)$ of law $(x,y)$ with $b=a-2v$ and $H(a,u,v)\ge n+\ell-q$. This is the construction in [`Flow.weighted_injective`](KatzTao/FourFlow.lean).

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

## 3. Crossing two copies

Let $A,B$ denote the marginal laws of the initial edge in that order. Write $t_G$ for the cost of an edge $G$. If a record $W$ can be recovered from $G$ and data $K$ which already determine its displacement, (2) gives
$$
H(W)\le H(K)+J_G-S_G=H(K)+n-t_G.
\tag{4}
$$
This is [`Flow.shiftBound`](KatzTao/Channel.lean). We use (4) to bound the cost of an output. A different description of the same record controls its deficit.

*Lemma 2 (crossing).* From an edge $P=(a,c)$ of marginals $A,B$ and state $(t,h)$ one obtains an edge $G$ of the same marginals with state $(t',h')$ satisfying
$$
t'\le2t+2q,\qquad
2h'\le h+n-2\ell+\alpha+\sigma+2q+t'.
\tag{5}
$$
The Lean theorem is [`Flow.cross`](KatzTao/Cross.lean).

*Proof.* Join $P$ over $a$ to the attachment $(a,u,v)$ of Lemma 1. Write $L=H(a)$, $R=H(c)$ and $U=H(u)$. The entropy of $(a,c,u,v)$ is at least $J_P+n+\ell-q-L$. Copy this quadruple over $(c,u)$, writing $(b,c,u,w)$ for the copy. The full record $W$ therefore satisfies
$$
H(W)\ge 2(J_P+n+\ell-q-L)-R-U.
\tag{6}
$$
Put $e=a-2v$ and $z=b-2w$. By exchangeability $G=(b,e)$ and $(a,z)$ have the same law. Both have marginals $A,B$.

For the cost take
$$
K=(a-c,b-c,u,v,w).
$$
It gives $b-e=(b-c)-(a-c)+2v$, and $b$ then recovers $c$ and $a$. The two attached points share $u$, so (2) gives
$$
H(K)\le2S_P+H(u,v,w)\le2S_P+2\ell-U.
$$
Comparing (4) with (6) now gives
$$
\begin{aligned}
t'&\le n+2S_P+2\ell-U-2(J_P+n+\ell-q-L)+R+U\\
&=2t+2q+2L+R-3n\le2t+2q.
\end{aligned}
$$

For the deficit use the description
$$
(b,c),\quad(b,e),\quad a-z,\quad u+w.
$$
In fact $(b-e+a-z)/2=v+w$. Subtraction from $u+w$ gives $u-v$, which determines $(u,v)$ by the support hypothesis. Now $a=e+2v$ and $w$ are known. The first two pairs share $b$, whose entropy is $L$, and $H(u+w)\le\sigma$. It follows that
$$
H(W)\le J_P+J_G-L+S_G+\sigma.
$$
Thus the second coordinate of $(b,e)$ costs only $J_G-L$ once $(b,c)$ has been read. Substituting (6) and $S_G=n+t'-h'$ gives
$$
2h'\le h- n-2\ell+2q+L+R+U+\sigma+t'.
$$
Use $L,R\le n$ and $U\le\alpha$ to obtain (5).

## 4. The midpoint count

The next operation allows the two input laws to differ. The order will matter because only the first displacement is held fixed when we take a copy.

*Lemma 3 (midpoint).* Let $P=(a,d)$ and $Q=(a,c)$ have the same starting law, of entropy at most $n$. Let $F=(a,e)$ be an initial edge satisfying (3) with that starting law. Suppose the states of $P,Q$ are $(t,h),(u,k)$. There are edges $I,J$, both starting with the law of $d$ and ending with the laws of $c,e$ respectively, whose states $(i,h'),(j,k')$ satisfy
$$
\begin{aligned}
i&\le t+u,\qquad j\le2t+2u+q,\\
h'+k'+\ell-n&\le h+k+t+j.
\end{aligned}
\tag{7}
$$
See [`Flow.transport`](KatzTao/Transport.lean).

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

It remains to charge the two deficits together. Consider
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
as required. In particular, no bound on either output deficit separately was needed.

## 5. Proof of Theorem 1

Apply Lemma 2 twice, beginning with the edge in (3). The successive costs are at most $q,4q,10q$. Write $h_0,h_1,h_2$ for the respective deficits. Since $n-2\ell+\alpha+\sigma=q+\alpha-\beta$, (5) gives
$$
\begin{aligned}
h_0&\le n-\beta+q,\\
2h_1&\le h_0+7q+\alpha-\beta,\\
2h_2&\le h_1+13q+\alpha-\beta.
\end{aligned}
\tag{9}
$$

Use the last edge in both positions of Lemma 3. Both outputs have law $B$ at each end. Their costs are bounded by $20q$ and $41q$, respectively. Write their deficits as $h_3,h_4$. Thus
$$
h_3+h_4+\ell-n\le 2h_2+(10+41)q.
$$
Use these two outputs in the indicated order, this time taking the reversed initial edge for $F$. The costs are at most $61q,123q$. As both final deficits are nonnegative,
$$
\ell-n\le h_3+h_4+(20+123)q.
$$
The coefficient $20$ here explains why the order matters. Adding and then applying (9) gives
$$
2(\ell-n)\le2h_2+194q,\qquad
4\ell\le5n+422q+3\alpha-4\beta.
$$
Substitution of $n$ and $q$ yields
$$
1702\ell\le857\alpha+845\beta+849\sigma+427\tau.
\tag{10}
$$
The calculation is [`Flow.iterate`](KatzTao/FourFlow.lean).

### Removing the support hypothesis

Let $p_f$ be the marginal mass function of each of the four input forms $f$, and let $w_f$ denote its coefficient in (10). On each nonempty difference fibre choose a support point minimizing
$$
\sum_f w_f\bigl(-\log p_f(f(x,y))\bigr).
$$
Give the chosen point the whole mass of the fibre. This preserves the difference law, and the mean of the displayed expression can only decrease. Under the new law each marginal entropy is bounded by the mean of $-\log p_f$ for that marginal, by Gibbs' inequality. Hence (10) applied to the new law gives (1) for the original law. See [`C3b.pick_diff` and `C3b.selected_cost`](KatzTao/Record/Sampling.lean).

For a nonempty finite set, put the uniform law on one representative of each difference. Then $\ell=\log D$, and the four logarithms of the image sizes bound the input entropies. Exponentiating (10) proves the weighted estimate. The weights sum to $2978$, so replacing each size by $M_4$ and taking square roots proves the second estimate. The empty set satisfies both directly.

## 6. A barrier for iteration

We specify the numerical information retained in the equal-bound case $\alpha=\beta=\sigma=\tau=m$. Put $n=5m-2\ell$ and $q=7m-4\ell$. A *model* consists of real $m\ge0,\ell$ and a set of states $(t,h)\in\mathbb R^2$. Require $h\ge0$ for every state and at least one state with $t\le q$, $h\le n-m+q$. Each state must admit a successor as in (5), now with
$$
t'\le2t+2q,\qquad 2h'\le h+3q+t'.
$$
Every ordered pair of states, including two copies of the same state, must admit both outputs of (7). The rules impose no restrictions on reuse or on the compatibility of marginals.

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

*Proof.* The calculation in Section 5 uses just the first set of rules, giving $851\ell\le1489m$ by [`Barrier.bound`](KatzTao/Barrier.lean). For the converse take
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

The state set need not arise from a joint law. In particular Theorem 2 gives no lower bound for $C_{3c}$. For instance, nothing in the rules relates the conditional laws of two edges along their common marginal.

## 7. Three projections

Let $G$ be an abelian group and $E\subseteq G^2$ finite. Keep the notation $X,Y,S,D$ and put $M=\max(X,Y,S)$. Define
$$
p=\frac{5435582}{2985125},\qquad
\gamma=\frac{623574}{2985125},\qquad p_0=1.820887.
$$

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
This proves (13), as in [`Three.graph`](KatzTao/Three.lean). Strict positivity follows from $\log(1/r)<1/r-1$ when $r>1$. The relative saving tends to zero as $M$ grows.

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

## Appendix B. The seven-vertex calculation

*Proof of Lemma 4.* Start with $(a,b)$ of law $(x,y)$. Draw $c$ as a copy of $b$ over $a$, then $d$ as a copy of $a$ over $(b,c)$. Finally draw $(u,v)$ as a copy of $(a,b)$ over $(a+b,c,d)$. Write $t=u-a$, so $v=b-t$. Each of
$$
(a,b),\ (a,c),\ (d,b),\ (d,c),\ (u,v),\ (u,c),\ (d,v)
$$
has the original law. In particular the difference at each of these seven vertices determines that pair. The pair $(b,c)$ has the law of $(y,z)$. This construction is [`C3b.exists_Q7A`](KatzTao/Record/Q7A.lean).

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

The cancellation can now be checked as follows.

1. For every S row verify $L(Z)\subseteq L^*(P)\cap L^*(Q)$. For every M row verify $L(Q)\subseteq L^*(P)$. Expand the rows and the two $E_k$ in entropies of words, concatenating words for joint observations.
2. Identify words having equal $L^*$. Also identify each word with its image under $(a,b,t)\mapsto(u,v,-t)$, and, when its letters have zero $t$ coefficient, under either of the two swaps above. Take the equivalence relation generated by these identifications. The swaps apply to the four-variable marginal only.
3. Sum coefficients in each class, dropping the empty word. In the order $a,b,s,bc,ab$ the nonzero totals are $2049390,802188,1336856,623574,-2985125$.

For the subgroup operations one may use integer row reduction. In each successive column use the Euclidean algorithm on rows with all preceding entries zero, retaining a positive pivot and reducing entries above it modulo the pivot. This uses only invertible integer row operations. The nonzero rows in this form are unique. Indeed the first pivot generates the projection onto the first nonzero column. The remaining rows give the reduced basis of the kernel of that projection by induction, and reduction modulo their pivots fixes the first row uniquely. The calculation yields (18), which is (14) since $s=a+b$.
