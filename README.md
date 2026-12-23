# Ordered deletion in the four-slope sum–difference problem

**PROVED in Lean.** For finite $E\subseteq\mathbb R^2$, let $X,Y,S,T,D$ count the distinct values of $x,y,x+y,x+2y,x-y$ on $E$, respectively. Put $M_4=\max(X,Y,S,T)$. The main theorem [`KatzTao.Ordered.four_slope`](KatzTao/Ordered.lean) gives

$$
D^{3001}\le M_4^{5250},\qquad
C_{3c}\le\frac{5250}{3001}=\frac74-\frac7{12004}<\frac{1489}{851}.
$$

The multiplicative constant is one. For $M_4>1$, [`Ordered.strict_four`](KatzTao/Strict.lean) gives the stronger finite bound

$$
3001\log D+\frac{4}{M_4^3}\le5250\log M_4.
$$

The [weighted forms](KatzTao/Ordered.lean) keep the projections separate. The entropy inequality holds for every finitely supported joint law of real $x,y$.

$$
\begin{aligned}
D^{3001}&\le X^{1522}Y^{1479}S^{1495}T^{754},\\
3001H(x-y)&\le1522H(x)+1479H(y)+1495H(x+y)+754H(x+2y).
\end{aligned}
$$

**NUMERICAL.** The exponent is approximately $1.7494168610$.

[Read the paper](PAPER2.md) ([PDF](PAPER2.pdf)). Sections 2–5 prove the [four-slope bound](https://teorth.github.io/optimizationproblems/constants/3c.html). Section 6 explains the limit of the previous argument.

## Where the improvement comes from

**PROVED.** Choose one point per difference. Two points of equal sum give a pair of labels. In the [crossing](KatzTao/Cross.lean) the decoder knows $(b,c)$ when it reads a third label $e$. The old estimate charged $H(e\mid b)$ and kept the edge $G=(b,e)$. Charging $H(e\mid c)$ instead brings in $I=(e,c)$. Its displacement can be read from just one of the two copies. For example, put $m=\log M_4$, $\ell=\log D$ and $q=7m-4\ell$ for a nonempty set. In the [first crossing](KatzTao/Tree.lean) the cost bounds are $2q$ for $I$ and $4q$ for $G$, with a bound on the **sum** of their deficits. Iterating this joint bound gives the exponent even with the deletion term set to zero.

Order supplies the finite correction. The decoder knows the sum of two ordinates before it reads the last sum. When the two ordinates add to twice the minimum, both must equal that minimum. Any last sum absent there is impossible. [Deleting those pairs](KatzTao/Deletion.lean) saves entropy. If the ordinate and sum laws are close enough to uniform, at least one of the two extreme ordinates gives such a deletion.

The previous [`Flow.four_slope`](KatzTao/Exponents.lean) gives $1489/851$. This is sharp for the earlier crossing and midpoint rules ([`Barrier.optimal`](KatzTao/Barrier.lean)), even after adding mixtures, concatenation and the popular-difference counts ([`Barrier.optimal_full`](KatzTao/Closure.lean)). The model attaining that ratio violates both the first two-edge estimate and $3001\ell\le5250m$. These are [`Barrier.independent` and `Barrier.beyond`](KatzTao/Tree.lean). The model tests the rules. It gives no lower bound for $C_{3c}$.

## Three projections and integer sumsets

The following bounds leave the unconditional exponents for 3b and 3a unchanged.

**3b · PROVED.** Put $M=\max(X,Y,S)$. Over the reals, [`Ordered.three_conditional`](KatzTao/TripleBound.lean) gives $D^{750250}\le M^{1366034}$ **if** $T^{250}\le M^{321}$. Without this hypothesis, [`Ordered.three_slope`](KatzTao/TripleBound.lean) improves the finite estimate at $p=5435582/2985125$. For nonempty $E$, write $r=M^{2-p}$ and let $N$ count the [triples in Section 8](KatzTao/Box.lean). Then

$$
D+\frac{623574}{2985125}M(\log r-1+1/r)
+\frac{267387}{2985125}D(1-N/M^3)\le M^p.
$$

Both corrections are positive for $M>1$. The [first correction](KatzTao/Three.lean) holds in any abelian group, as does the [finite-range bound](KatzTao/Range.lean) $D\le M^{1.820887}$ for $M\le65536$.

**3a · PROVED.** For nonempty finite integer sets $A,B,C$ of sizes $a,b,c$, [`Integer.triangle`](KatzTao/Integer.lean) gives

$$
ab+(|A-B|+c)(c-1)\le |A+C|\,|B+C|.
$$

Intervals attain equality. Write $S=|A+B|$ and assume $S\le Ka$ for a positive integer $K$. The estimate $|A-B|\le KS^{162/125}$ is proved outside the window $S^{37}<b^{125}<S^{88}$. Section 9 explains the restriction.

## Earlier results

**PROVED.** The [first paper](PROOF.md) ([PDF](PAPER.pdf)) gives two counting proofs for the four projections. The exponent $2140/1223$ is [`KatzTao.Mid.four_slope`](KatzTao/Power.lean). The shorter argument gives $7446/4255$ in [`KatzTao.Short.four_slope`](KatzTao/Short.lean).

For a finite set $E\subseteq V\times V$ in a real vector space and nonzero real $b,s$, suppose that each of

$$
x,\quad y,\quad (1-b)x-y,\quad (1+b)x-y,\quad bx+sy,\quad bx-sy
$$

takes at most $M$ values. Then $D^{184183}\le M^{322306}$. This family includes the slopes $0,\infty,1/2,-1/4,5/3,-5/3$ for $b=3,s=5$ in the convention of [Katz and Tao, Theorem 3.3](https://arxiv.org/pdf/math/0102135#page=4). At $b=1$ the third form is $-y$, so five projections suffice. See [`KatzTao.Mid.six_vector`, `six_slope` and `five_slope`](KatzTao/Slopes.lean).

## Verification

The project pins [Lean 4.35.0](lean-toolchain) and [Mathlib](lake-manifest.json). To build the library and print the statements and axiom dependencies in [the entry point](KatzTao.lean), run

```sh
lake exe cache get
lake build
lake env lean KatzTao.lean
lake env leanchecker -v KatzTao
```

The [axiom report](audit.log) covers 52 declarations and lists only `propext`, `Classical.choice` and `Quot.sound`. The [kernel log](kernel.log) records replay of all 55 local modules.

## Credits and license

The label $x-y+y'$ for a partner $(x',y')$ of equal sum appears in [Bronder's manuscript, Section 4](https://github.com/Aargau/katz-tao-four-slope/blob/main/paper/katz_tao_four_slope.tex).

[The entropy library and seven-vertex certificate](KatzTao/Record) adapt the [C3bRecord contributors' Lean sources at `f1fde600`](https://github.com/Dimweaker/c3b-katz-tao-5435582-2985125/tree/f1fde600a40895638dd1fa5d4051adcf8f8f33b1) under the [MIT license](KatzTao/Record/LICENSE). The adaptation exposes the first pair of ordinates and retains its joint entropy and two further joint observations in the certificate. The rest of the repository is licensed under [Apache 2.0](LICENSE).

This work was produced with AI assistance under Mark Watson's direction. The results are machine-checked in Lean. The work has not been peer reviewed.
