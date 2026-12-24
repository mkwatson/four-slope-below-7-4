# The four-slope sum–difference problem

**PROVED in Lean.** Let $E$ be a finite subset of the real plane. Write $X,Y,S,T,D$ for the numbers of values of $x,y,x+y,x+2y,x-y$ on $E$, respectively. Put $M_4=\max(X,Y,S,T)$. The main theorem [`KatzTao.Double.four_slope`](KatzTao/Double.lean) gives

$$
D^{2553}\le M_4^{4466},\qquad
C_{3c}\le\frac{4466}{2553}=\frac74-\frac7{10212}<\frac{5152}{2945}.
$$

The constant is one. For $M_4>1$, [`Double.strict_four`](KatzTao/Strict.lean) gives $2553\log D+4/M_4^3\le4466\log M_4$. The [weighted bounds](KatzTao/Double.lean) keep the four projections separate. The second holds for every finitely supported joint law of real $x,y$.

$$
\begin{aligned}
D^{2553}&\le X^{1298}Y^{1255}S^{1271}T^{642},\\
2553H(x-y)&\le1298H(x)+1255H(y)+1271H(x+y)+642H(x+2y).
\end{aligned}
$$

**NUMERICAL.** The exponent falls from $1.749405772496$ to $1.749314531923$.

[Read the paper](PAPER2.md) ([PDF](PAPER2.pdf)). Sections 2–5 prove the [3c bound](https://teorth.github.io/optimizationproblems/constants/3c.html). Section 6 identifies the limits of the argument.

## Reading one collision twice

**PROVED.** Choose one point per difference. Seven [triangle crossings](KatzTao/Cross.lean) produce eight pairs of labels. The gain comes when we combine these pairs. Join $(a,d)$ and $(a,c)$ over $a$. Draw a conditionally independent copy $(b,f,c)$ of $(a,d,c)$ given $(a-d,c)$, so $a-d=b-f$. Attach the initial pair $(a,e)$ over $a$. The two outputs are $(d,c)$ and $(f,e)$.

The [first estimate](KatzTao/Transport.lean) reads $a+e=b+d-(f-e)$. The second also uses $f-e=(f-c)-(a-c)+(a-e)$. Exchangeability identifies the laws of $(a,f)$ and $(b,d)$. When we add the two entropy counts for the full sample, these terms cancel. For input costs $t,u$ and $q=7\log M_4-4\log D$ on a nonempty graph, the charge drops from $3t+2u+q$ to $2t+2u+q$. Across the [seven pairings](KatzTao/Double.lean) this saves $98q$.

The proof uses conditional copies and Shannon inequalities. The [scalar model](KatzTao/JointBarrier.lean) shows that $4466/2553$ is sharp for the rules in Section 6 with both estimates imposed on the same outputs. This gives no lower bound on $C_{3c}$.

## Three projections (3b)

**PROVED.** Put $M_3=\max(X,Y,S)$. For every finite graph in an abelian group, [`C3b.Cuts.c_all_abelian_upper_bound`](KatzTao/Next.lean) gives

$$
D^{48908630875}\le M_3^{89057199778},\qquad
C_{3b}\le\frac{89057199778}{48908630875}<\frac{516329538}{283559003}<\frac{5435582}{2985125}.
$$

Here there is no hypothesis on $T$. We change one of the two non-Shannon inequalities in the [seven-vertex certificate](KatzTao/Record/Certificate.lean). The [one-copy rule and Zhang–Yeung inequality](KatzTao/Record/CopyRules.lean) and the [three-copy rule](KatzTao/Record/Exchange.lean) are proved for finite laws. Starting with Zhang–Yeung already improves the [earlier bound](KatzTao/ThreeImproved.lean). Starting with $E_{15}$ from [Appendix A](PAPER2.md#appendix-a-the-four-variable-inequalities) gives the displayed fraction.

Earlier uses of non-Shannon inequalities include [Kleinwaks on 3a](https://github.com/kleinwaks/sum-difference), [Tomar on 3b](https://www.mefyi.com/papers/sum-difference-exponents/sum-difference-exponents.pdf) and the [C3bRecord proof of 3b](KatzTao/Record/NonShannonCuts.lean).

**NUMERICAL.** The exponent is about $1.820889241525$, an improvement of $3.52\times10^{-10}$ over $516329538/283559003$.

**PROVED.** Over the reals, [`Ordered.strict_tilted`](KatzTao/ThreeImproved.lean) gives a finite correction at $516329538/283559003$ for $M_3>1$. The smaller exponent $1340540/736250$ in [`Triangle.three_conditional`](KatzTao/Triangle.lean) requires $T^{250}\le M_3^{321}$. The earlier [diagonal estimate](KatzTao/Three.lean) still gives [an exponent of $1.820887$ for $M_3\le65536$](KatzTao/Range.lean).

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

**PROVED.** The [first paper](PROOF.md) ([PDF](PAPER.pdf)) gives the counting proofs of [$2140/1223$](KatzTao/Power.lean) and [$7446/4255$](KatzTao/Short.lean). The [one-edge crossing](KatzTao/Exponents.lean) gives $1489/851$, sharp for the [earlier rules](KatzTao/Closure.lean). Keeping two outputs gives [$5250/3001$](KatzTao/Ordered.lean). Charging the three sides of the [triangle](KatzTao/Triangle.lean) gives $5152/2945$, sharp for the [ordered rules](KatzTao/Model.lean) with only the first midpoint estimate. The [first split](KatzTao/Tree.lean) already excludes the model that attains $1489/851$.

## Verification

The project pins [Lean 4.35.0](lean-toolchain) and [Mathlib](lake-manifest.json). To build the library and print the statements and axiom dependencies in [the entry point](KatzTao.lean), run

```sh
lake exe cache get
lake build
lake env lean KatzTao.lean
lake env leanchecker -v KatzTao
```

The [axiom report](audit.log) covers 131 declarations and lists only `propext`, `Classical.choice` and `Quot.sound`. The [kernel log](kernel.log) records replay of all 70 local modules.

## Credits and license

The label $x-y+y'$ for a partner $(x',y')$ of equal sum appears in [Bronder's manuscript, Section 4](https://github.com/Aargau/katz-tao-four-slope/blob/main/paper/katz_tao_four_slope.tex).

[The entropy library and seven-vertex certificate](KatzTao/Record) adapt the [C3bRecord contributors' Lean sources at `f1fde600`](https://github.com/Dimweaker/c3b-katz-tao-5435582-2985125/tree/f1fde600a40895638dd1fa5d4051adcf8f8f33b1) under the [MIT license](KatzTao/Record/LICENSE). The adaptation retains joint observations and adds the copy rules and the corresponding certificate weights. The rest of the repository is licensed under [Apache 2.0](LICENSE).

This work was produced with AI assistance under Mark Watson's direction. The results are machine-checked in Lean. The work has not been peer reviewed.
