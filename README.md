# The four-slope sum–difference problem

For a finite set $E$ in the real plane let $X,Y,S,T,D$ count the values of $x,y,x+y,x+2y,x-y$, respectively, and put $M_4=\max(X,Y,S,T)$. We prove
$$
D^{2553}\le X^{1298}Y^{1255}S^{1271}T^{642}\le M_4^{4466}.
$$
In particular, the [four-slope constant](https://teorth.github.io/optimizationproblems/constants/3c.html) satisfies
$$
C_{3c}\le\frac{4466}{2553}=\frac74-\frac7{10212}<\frac{5152}{2945}.
$$
The constant in the first inequality is one. When $M_4>1$ we gain a further $4/M_4^3$ on the left of $2553\log D\le4466\log M_4$.

The proof of [`KatzTao.Double.four_slope`](KatzTao/Double.lean) counts the entropy of one conditional copy in two ways. Exchangeability gives the same term on opposite sides of the two estimates. Their sum saves $98q$ over seven pairings, where $q=7\log M_4-4\log D$ for a nonempty graph. The [paper](PAPER2.pdf) proves sharpness for the scalar rules of §6 only. This gives no lower bound on $C_{3c}$.

## Three projections

For any finite graph in an abelian group put $M_3=\max(X,Y,S)$. With no condition on $T$ we prove
$$
D^{48908630875}\le M_3^{89057199778},\qquad
C_{3b}\le\frac{89057199778}{48908630875}<\frac{516329538}{283559003}<\frac{5435582}{2985125}.
$$
This improves the preceding exponent by about $3.52\times10^{-10}$. The argument changes one non-Shannon inequality in the C3bRecord certificate. Earlier applications include Kleinwaks on 3a and Tomar on 3b.

[Sections 7–10](PAPER2.md#7-three-projections-3b) give the finite corrections, the integer sumset results and the six-slope bound. The [first paper](PAPER.pdf) gives the counting proofs at $2140/1223$ and $7446/4255$.

## Verification

With Lean and Mathlib 4.35.0, run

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
