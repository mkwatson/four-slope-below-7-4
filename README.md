# A four-slope sum–difference bound

For every finite set $E\subseteq\mathbb R^2$, write $X,Y,S,T,D$ for the numbers of distinct values of $x,y,x+y,x+2y,x-y$ on $E$, respectively. Then

$$
D^{851}\le \max(X,Y,S,T)^{1489}.
$$

Thus the [four-slope constant](https://teorth.github.io/optimizationproblems/constants/3c.html) satisfies $C_{3c}\le 1489/851=7/4-1/3404$. The multiplicative constant is one. The Lean theorem is [`KatzTao.Flow.four_slope`](KatzTao/Exponents.lean).

Keeping the four sizes separate gives [`KatzTao.Flow.weighted_four`](KatzTao/Exponents.lean),

$$
D^{1702}\le X^{857}Y^{845}S^{849}T^{427}.
$$

For any finitely supported joint law of real random variables $x,y$, [`KatzTao.Flow.weighted_entropy`](KatzTao/Exponents.lean) gives

$$
1702H(x-y)\le857H(x)+845H(y)+849H(x+y)+427H(x+2y).
$$

The argument joins two points of equal sum and associates two labels to the pair. In one of the subsequent counts the decoder already knows an endpoint. Charging only the conditional entropy of the other endpoint gives the saving.

## Scope of the method

The exponent $1489/851$ is sharp for the [cross and midpoint inequalities](KatzTao/Barrier.lean), even with unrestricted iteration and reuse of both outputs. The [larger system](KatzTao/Closure.lean) also admits convex combinations, concatenation and the earlier popular-difference counts. A single model attains equality in both systems. This gives a limit on deductions from the specified inequalities and leaves open the value of $C_{3c}$. The two theorems are `KatzTao.Barrier.optimal` and `KatzTao.Barrier.optimal_full`.

[The paper](PAPER2.md) ([PDF](PAPER2.pdf)) gives the proof and the three-projection argument below.

## Three projections

For a finite subset of the square of any abelian group, let $M=\max(X,Y,S)$. If $M\le65536$, then $D\le M^{1.820887}$ by [`KatzTao.Three.bounded`](KatzTao/Range.lean). No bound on $T$ is needed.

For $M\ge1$, put $p=5435582/2985125$ and $r=M^{2-p}$. The all-size estimate [`KatzTao.Three.three_slope`](KatzTao/Three.lean) is

$$
D+\frac{623574}{2985125}M(\log r-1+1/r)\le M^p.
$$

The correction is positive for $M>1$ and is $o(M^p)$.

## Earlier results

The [first paper](PROOF.md) ([PDF](PAPER.pdf)) gives two counting proofs for the four projections. The exponent $2140/1223$ is [`KatzTao.Mid.four_slope`](KatzTao/Power.lean). The shorter argument gives $7446/4255$ in [`KatzTao.Short.four_slope`](KatzTao/Short.lean).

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
```

The [axiom report](audit.log) lists only `propext`, `Classical.choice` and `Quot.sound`. The [kernel log](kernel.log) records replay of all 48 local modules.

## Credits and license

The label $x-y+y'$ for a partner $(x',y')$ of equal sum appears in [Bronder's manuscript, Section 4](https://github.com/Aargau/katz-tao-four-slope/blob/main/paper/katz_tao_four_slope.tex).

[The entropy library and seven-vertex certificate](KatzTao/Record) adapt the [C3bRecord contributors' Lean sources at `f1fde600`](https://github.com/Dimweaker/c3b-katz-tao-5435582-2985125/tree/f1fde600a40895638dd1fa5d4051adcf8f8f33b1) under the [MIT license](KatzTao/Record/LICENSE). The adaptation exposes the first pair of ordinates and retains its joint entropy in the certificate. The rest of the repository is licensed under [Apache 2.0](LICENSE).

This work was produced with AI assistance under Mark Watson's direction. The results are machine-checked in Lean. The work has not been peer reviewed.
