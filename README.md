# The four-slope sum–difference problem

**PROVED in Lean.** Let $E$ be a finite subset of the real plane. Write $X,Y,S,T,D$ for the numbers of values of $x,y,x+y,x+2y,x-y$ on $E$, respectively. Put $M_4=\max(X,Y,S,T)$. The main theorem [`KatzTao.Triangle.four_slope`](KatzTao/Triangle.lean) gives

$$
D^{2945}\le M_4^{5152},\qquad
C_{3c}\le\frac{5152}{2945}=\frac74-\frac7{11780}<\frac{5250}{3001}.
$$

The constant is one. For $M_4>1$, [`Triangle.strict_four`](KatzTao/Strict.lean) gives $2945\log D+4/M_4^3\le5152\log M_4$. The [weighted bounds](KatzTao/Triangle.lean) keep the four projections separate. The second holds for every finitely supported joint law of real $x,y$.

$$
\begin{aligned}
D^{2945}&\le X^{1494}Y^{1451}S^{1467}T^{740},\\
2945H(x-y)&\le1494H(x)+1451H(y)+1467H(x+y)+740H(x+2y).
\end{aligned}
$$

**NUMERICAL.** The exponent is $1.749405772496$ to twelve decimal places.

[Read the paper](PAPER2.md) ([PDF](PAPER2.pdf)). Sections 2–5 prove the [3c bound](https://teorth.github.io/optimizationproblems/constants/3c.html). Section 6 proves optimality for the ordered crossing rules.

## Why the triangle helps

**PROVED.** Choose one point per difference. The [crossing](KatzTao/Cross.lean) produces three labels $b,c,e$. The decoder pays for the triple and for a separate displacement with the law of $b-e$. The pairs $(b-c,e-c)$ and $(b,e)$ both determine $b-e$. Together they recover the triple. Submodularity therefore gives

$$
H(b,c,e)+H(b-e)\le H(b,e)+H(b-c)+H(e-c).
$$

This pays for the extra displacement in full. In the equal-bound case put $q=7\log M_4-4\log D$ for a nonempty graph. The new estimate saves $q$ at each of [seven crossings](KatzTao/Tree.lean). The power bound holds with all deletions set to zero. [Order](KatzTao/Deletion.lean) gives the finite correction by ruling out pairs of observations at the extreme ordinates.

**PROVED.** The exponent $5152/2945$ is sharp for the [specified scalar rules](KatzTao/Limit.lean), even allowing an additive constant in the logarithmic bound and a fresh deletion credit in $[0,1]$ at every crossing. [`Barrier.Triangle.optimal` and `simultaneous`](KatzTao/Model.lean) construct abstract states satisfying all these rules. They give no lower bound on $C_{3c}$.

## Three projections (3b)

**PROVED.** Put $M_3=\max(X,Y,S)$. For any finite graph in an abelian group, [`C3b.Tilt.c_all_abelian_upper_bound`](KatzTao/ThreeImproved.lean) gives

$$
D^{283559003}\le M_3^{516329538},\qquad
\frac{516329538}{283559003}<\frac{5435582}{2985125}.
$$

There is no condition on $T$. The proof changes two coefficients in a [four-variable entropy inequality](KatzTao/Record/Tilt.lean) and reweights the [seven-vertex certificate](KatzTao/Record/Certificate.lean).

**NUMERICAL.** The gain over the [listed provisional fraction](https://github.com/teorth/optimizationproblems/blob/main/constants/3b.md) is only $6.17\times10^{-10}$. The exponents are approximately $1.820889241877$ and $1.820889242494$, respectively. The comparison uses the fractions before rounding.

**PROVED.** Over the reals, [`Ordered.strict_tilted`](KatzTao/ThreeImproved.lean) gives a further finite correction for $M_3>1$. The smaller exponent $1340540/736250$ in [`Triangle.three_conditional`](KatzTao/Triangle.lean) requires $T^{250}\le M_3^{321}$. The earlier [diagonal estimate](KatzTao/Three.lean) still gives [an exponent of $1.820887$ for $M_3\le65536$](KatzTao/Range.lean).

## Integer sumsets

**3d and 3e · PROVED.** For a nonempty finite $A\subset\mathbb Z$ put $a=|A|$, $S=|A+A|$ and $D=|A-A|$. The [finite bounds](KatzTao/OrderedGrowth.lean) are

$$
a(S+a-1)\le D^2,\qquad D^2(D+3a)\le S^4\quad(a>1).
$$

The first holds also for $a=1$. These strengthen the finite estimates at exponents $2$ and $4/3$, respectively.

**3a · PROVED.** For nonempty finite integer sets $A,B$, write $S=|A+B|$ and suppose $S\le K|A|$ for a positive integer $K$. By the [ordered triangle inequality](KatzTao/Integer.lean) and the [fivefold sum estimate](KatzTao/Fivefold.lean), a failure of $|A-B|\le KS^{162/125}$ requires [$S^{49}<|B|^{125}<S^{88}$](KatzTao/Window.lean). The middle range remains open here.

## Six slopes

**PROVED.** For finite $E\subseteq V\times V$ in a real vector space and nonzero real $b,s$, suppose each of

$$
x,\quad y,\quad (1-b)x-y,\quad (1+b)x-y,\quad bx+sy,\quad bx-sy
$$

takes at most $M$ values. Then [`Six.six_vector`](KatzTao/Six.lean) gives $D^{44013}\le M^{77018}$, improving [the earlier exponent $322306/184183$](KatzTao/Slopes.lean). At $b=1$ the third form is redundant. For $b=3,s=5$ the slopes are $0,\infty,1/2,-1/4,5/3,-5/3$ in the convention of [Katz and Tao, Theorem 3.3](https://arxiv.org/pdf/math/0102135#page=4).

## Earlier four-slope bounds

**PROVED.** The [first paper](PROOF.md) ([PDF](PAPER.pdf)) gives the counting proofs of [$2140/1223$](KatzTao/Power.lean) and [$7446/4255$](KatzTao/Short.lean). The [one-edge crossing](KatzTao/Exponents.lean) gives $1489/851$, sharp for the [earlier rules](KatzTao/Closure.lean). Keeping two outputs gives [$5250/3001$](KatzTao/Ordered.lean). The [first split](KatzTao/Tree.lean) already excludes the model that attains $1489/851$.

## Verification

The project pins [Lean 4.35.0](lean-toolchain) and [Mathlib](lake-manifest.json). To build the library and print the statements and axiom dependencies in [the entry point](KatzTao.lean), run

```sh
lake exe cache get
lake build
lake env lean KatzTao.lean
lake env leanchecker -v KatzTao
```

The [axiom report](audit.log) covers 91 declarations and lists only `propext`, `Classical.choice` and `Quot.sound`. The [kernel log](kernel.log) records replay of all 64 local modules.

## Credits and license

The label $x-y+y'$ for a partner $(x',y')$ of equal sum appears in [Bronder's manuscript, Section 4](https://github.com/Aargau/katz-tao-four-slope/blob/main/paper/katz_tao_four_slope.tex).

[The entropy library and seven-vertex certificate](KatzTao/Record) adapt the [C3bRecord contributors' Lean sources at `f1fde600`](https://github.com/Dimweaker/c3b-katz-tao-5435582-2985125/tree/f1fde600a40895638dd1fa5d4051adcf8f8f33b1) under the [MIT license](KatzTao/Record/LICENSE). The adaptation retains joint observations and adds the new four-variable inequality and its certificate. The rest of the repository is licensed under [Apache 2.0](LICENSE).

This work was produced with AI assistance under Mark Watson's direction. The results are machine-checked in Lean. The work has not been peer reviewed.
