---
geometry: [margin=0.95in]
papersize: letter
fontsize: 11pt
colorlinks: true
urlcolor: teal
header-includes:
  - \usepackage{newtxtext,newtxmath}
  - \setlength{\parskip}{4pt}
  - \setlength{\parindent}{0pt}
  - \setlength{\abovedisplayskip}{6pt}
  - \setlength{\belowdisplayskip}{6pt}
  - \linespread{1.08}
  - \pagestyle{plain}
---

# Four projections and a common midpoint

**Theorem.** For a finite $G\subset\mathbb R^2$, write $P_f(G)=\{f(x,y):(x,y)\in G\}$ and put
$$
 L_0=|P_{x-y}(G)|,\qquad
 M=\max_{f\in\{x,y,x+y,x+2y\}}|P_f(G)|.
$$
We improve the [Katz–Tao bound](https://arxiv.org/abs/math/9906097) for these four fixed projections to
$$
 \boxed{L_0^{1223}\le M^{2140}},\qquad \frac{2140}{1223}=\frac74-\frac{1}{4892}.
$$
Sections 1 and 2 give a self-contained proof of the [earlier gain](https://github.com/teorth/optimizationproblems/pull/1447) $1/17020$. Section 3 uses the original points a second time to produce more popular differences.

## 1. Two labels for one pair

The empty case is immediate. Keep one point per difference. Discard ordinates occurring at most $L_0/(2M)$ times. The remaining graph $E$ has size $L\ge L_0/2$, and each remaining ordinate occurs at least $L/(2M)$ times. We prove bounds up to absolute constants, removed at the end of §2. Thus $L<M$ is immediate, and we assume $L\ge M>0$.

Put $h=\lfloor L/(2M)\rfloor+1$. Each point on a sum line of size at least $h$ chooses $h$ partners on that line, possibly itself. Smaller lines contain at most $L/2$ points in total, so we have $R\ge L^2/(4M)$ ordered pairs. For $((x,y),(x',z))$ put $d=x-y$, $t'=x'+2z$. Since $x+y=x'+z$,
$$
 a=d+z=t'-2y=2x-x',\qquad b=d-z=x'-2y=2x-t'.
$$
The first label occurs in [Bronder, §4](https://github.com/Aargau/katz-tao-four-slope/blob/main/paper/katz_tao_four_slope.tex). Keeping both labels from the same partner makes their midpoint the difference we want to count.

Discard a pair if either $(y,t')$ or $(y,x')$ occurs at most $R/(4M^2)$ times, counting before either deletion. At least half survive. For each surviving $a$, choose one original class $(y,t')$ giving it. In this class the pairs $(x,x')$ are distinct, and these pairs determine $a$. Hence there are at most $4M^4/R$ values of $a$. The same argument with $(y,x')$ and $(x,t')$ works for $b$.

Use the labels as vertices and draw the link $(a,z)$ from $a$ to $a-2z=b$. This encoding is injective. The midpoint $a-z=d$ determines $(x,y)$, then $z$ gives $x'$. Each midpoint occurs at most $h$ times. Include reverse links $(b,-z)$, merging duplicates. Put $Y=\{\pm y:(x,y)\in E\}$ and $W=2M$, so $|Y|\le W$.

We may retain a nonempty vertex set $P$ of size $N$ and links $F$ within it with
$$
 N\ll M^5/L^2,\quad \deg_F(a)\ge W/q\quad(a\in P),\quad
 q\ll M^7/L^4,\quad H:=2h\ll L/M. \tag{1}
$$
Indeed, the original average outdegree $D_0$ is at least $(R/2)/(8M^4/R)\gg L^4/M^6$. Delete vertices of current outdegree below $D_0/4$. Each deletion removes fewer than $D_0/2$ directed links, so at least half remain. Take $q=\lceil 4W/D_0\rceil$, using $D_0\le W$. Midpoint multiplicity is at most $H$.

For a shift $u$, let $\rho(u)=|\{a\in P:a-2u\in P\}|$, $Z_k=\{u:k\rho(u)\ge N\}$ and $z_k=|Z_k|$. Then $z_k\le kN$ by counting ordered pairs. Also $W\le 2qz_{2q}$, since at most $NW/(2q)$ links of $F$ have shifts outside $Z_{2q}$.

\newpage

## 2. Counting midpoints

Here a link in $P$ means any $(a,u)$ with $a,a-2u\in P$. Take nonempty finite shift sets $U,V$ and a set $D$ of $J>0$ links in $P$ with shifts in $V$. Suppose $sJ\ge N|V|$. Take a set of at least $J|U|/(2r)$ triples $(a,u,v)$ with $(a,v)\in D$, $u\in U$ and $a-2u\in P$. Suppose every triple satisfies $i=v-u\in I$ and $a-2u\in A\subseteq P$. All density parameters are positive.

**Claim.** Put $\ell=8qr^2s^2$. Let $B$ consist of shifts with at least $N/\ell$ starts in $A$ and ends in $P$. Then
$$
 |U||V|W\le 8qr^2s\,|I||B|H. \tag{2}
$$

Match two triples $(a,u,v),(b,u,t)$ at $(u,c)$, where $c=a-2v=b-2t$. There are at most $|U|N$ keys. Cauchy–Schwarz gives at least $J^2|U|/(4r^2N)$ ordered matches. Adjoin $(a,y)\in F$. This gives at least $J|U||V|W/(4qr^2s)$ choices.

The shift $j=t+y-u-v$ goes from $b-2u\in A$ to $a-2y\in P$. For fixed $u,v,t,y$ its start determines the configuration. Thus at most $N|U||V|^2W/\ell$ choices have $j\notin B$, at most half the lower bound. Record $((b,t),i,j)$ for the rest. Since
$$
 a-y=b-t+i-j,
$$
there are at most $H$ choices of $(a,y)$ per record. Then $v=(a-c)/2$ and $u=v-i$. This gives at most $J|I||B|H$ choices. Cancelling $J$ proves (2).

**A useful specialization.** Suppose there are at least $J|U|/r$ triples before imposing $i\in I$. Use $A=P$, $I=Z_{2rs}$. For fixed $u,v$, the shift $i$ joins $a-2u$ to $a-2v$. At most $N|U||V|/(2rs)\le J|U|/(2r)$ triples fail this test. By (2) and $z_k\le kN$,
$$
 |U||V|W\le 8qr^2s\,z_{2rs}z_{8qr^2s^2}H
 \le128q^2r^5s^4N^2H. \tag{3}
$$

**A short proof below $7/4$.** Take $U=V=Z_k$, $r=s=k$ and all $J$ links. Squaring the degrees and summing gives at least $J^2/N\ge Jz_k/k$ triples. The first inequality of (3) iterates. With $K=64q$, start from $z_k\le 2kN$. An estimate
$$
 z_k^d W^n\le K^a(2k)^b N^d H^n
$$
at both successor thresholds gives the next one with $(d,n,a,b)$ replaced by
$(2d,2n+d,2a+b+d,6b+3d)$, since $(4k^2)(16qk^4)\le K(2k)^6$.
Five steps from $(1,0,0,1)$ give $(32,80,3408,13584)$. Taking $k=2q$ gives
$$
 W^{112}\le K^{32+3408+13584}N^{32}H^{80},\qquad W^7\le K^{1064}N^2H^5.
$$
By (1), $M^2\ll K^{1064}L$, whence $L_0^{4255}\ll M^{7446}$.

**Removing losses.** Any fixed power of $1+\log M$ and any constant disappear on Cartesian powers. Map $n$ points of $G$ to $\sum_{j=1}^n\lambda^j(x_j,y_j)$. Outside finitely many roots of nonzero polynomials all $L_0^n$ distinct difference words remain distinct. Each input image has size at most $M^n$. Take $n$th roots and let $n$ tend to infinity.

\newpage

## 3. A stronger pairing

**Cross two links.** Let $Z$ be a nonempty finite set of shifts supporting $J$ links in $P$ with $kJ\ge N|Z|$. We show
$$
 JL^2\ll NM^2 q^2 z_{64q^2k^2}^2. \tag{4}
$$
To a link $(a,u)$ attach a sign $\epsilon=\pm1$ and a point $(x,v)\in E$ with $(a,\epsilon v)\in F$. Each link gives at least $L/q$ choices by the ordinate condition on $E$. Split each vertical fibre of $E$ into blocks of size $\lfloor L/M\rfloor+1$ and at most one shorter remainder. There are at most $2M$ blocks. Match two choices in the same block, with the same sign and same far endpoint $a-2u=b-2t$. Write $(b,t)$ and $(x,w)$ for the second link and point. There are at most $4MN$ keys, hence at least $J^2L^2/(4NMq^2)$ matches by Cauchy–Schwarz.

The shifts
$$
 i=\epsilon v-u+t,\qquad j=\epsilon w+u-t
$$
join $b$ to $a-2\epsilon v$ and $a$ to $b-2\epsilon w$, respectively. Put $p=64q^2k^2$. Fix the two points, sign and shifts $u,t$. If $i$ or $j$ lies outside $Z_p$, there are at most $N/p$ choices of the start. There are at most $2L^2/M$ ordered pairs in common blocks. Even counting both failures, losses are at most $8L^2|Z|^2N/(Mp)$, at most half the lower bound. Record $((b,t),\epsilon,x+w,i,j)$. Subtracting $\epsilon(i+j)$ from $x+w$ recovers $x-v$, hence both points, then $u,a$. This proves (4).

First use $Z=Y$, $k=q$, $J\ge NW/q$. Then take all links with shifts in $Z_p$ for $p=64q^4$. Writing $k=64q^2p^2=64^3q^{10}$, the two applications of (4) give
$$
 L^2\ll Mq^3 z_p^2,\qquad z_pL^2\ll M^2 q^6 z_k^2.
$$
Square the second estimate and substitute the first to get
$$
 L^6\ll q^{15}M^5 z_k^4. \tag{5}
$$

**Keep the two outputs together.** Start with all $J$ links of $Z=Z_k$. Before exclusions there are at least $J^2/N$ triples $(a,u,v)$ as in §2. Group them by the number of representations of $i=v-u$ in $Z^2$. Keep the largest class of triples with this number in $[d,2d)$ for a power of two $d$. There are $m\ll 1+\log M$ classes since $|Z|\le N^2$. Let $I$ be the retained shifts, so $d|I|\le |Z|^2$.

Let $A$ consist of starts offering at least $|I|/(4mk^2)$ shifts in $I$ into $P$. Discard triples with $a-2u\notin A$. Each start and $i$ allow at most $2d$ triples, so we lose at most $N|Z|^2/(2mk^2)\le J^2/(2mN)$. This leaves at least $J|Z|/(2mk)$ triples. Apply (2) with $r=mk$, $s=k$. Its output $B$ has at least $N|B|/(8qm^2k^4)$ links starting in $A$. For each such link at least $|I|/(4mk^2)$ first shifts are available by definition of $A$. Thus (3) applies to $I,B$ with $r=4mk^2$, $s=8qm^2k^4$. Multiplying (2) by the last bound in (3) and cancelling $|I||B|$ gives
$$
 z_k^2 W^2\ll q^7m^{15} k^{29} N^2 H^2.
$$
Since $15+2(7+10\cdot29)=609$, (5) and (1) give
$$
 L^6\ll q^{609}m^{30} MN^4H^4,\qquad L^{10}\ll q^{609}m^{30}M^{17}.
$$
Eliminating $q$ yields $L_0^{2446}\ll m^{30}M^{4280}$. The power argument in §2 proves the theorem.
