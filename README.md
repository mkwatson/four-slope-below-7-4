# A four-slope sum–difference bound below 7/4

**Theorem (Lean 4, Mathlib only).** For every finite set E ⊆ ℝ², let L be the number of distinct values of x − y on E, and let M be the largest of the numbers of distinct values of x, y, x + y and x + 2y on E. Then

    L^1223 ≤ M^2140,   so   L ≤ M^c  with  c = 2140/1223 = 7/4 − 1/4892 ≈ 1.7497956.

This improves the exponent 7/4 of Katz and Tao ([KT1999](https://doi.org/10.4310/MRL.1999.v6.n6.a3)) for the four-slope sum–difference constant C_3c, as recorded in [Tao's optimization-constants table](https://teorth.github.io/optimizationproblems/constants/3c.html). There is no multiplicative constant.

- Lean statement: `KatzTao.Mid.four_slope` in [KatzTao/Power.lean](KatzTao/Power.lean). A shorter, separate proof of the earlier bound L^4255 ≤ M^7446 is `KatzTao.Short.four_slope` ([KatzTao/Short.lean](KatzTao/Short.lean)). It names the five projections explicitly and has no other hypotheses. Taking A = {x}, B = {y} and G = E gives the table's formulation.
- Axioms: only `propext`, `Classical.choice` and `Quot.sound` ([audit.log](audit.log)). There is no `sorry`, `admit` or `native_decide`. Kernel replay with `leanchecker` passed for all 12 modules ([kernel.log](kernel.log)).
- Paper: [PROOF.md](PROOF.md) ([PDF](PAPER.pdf), 3 pages). It pairs the two labels d ± y′ obtained from a single same-sum partner, which share a midpoint, then iterates a popular-difference count on their common endpoint set. The first two pages prove 7446/4255 and the third proves 2140/1223.

**Credit and status.** The label d + y′ from a same-sum partner appears in [Bronder's four-slope manuscript](https://github.com/Aargau/katz-tao-four-slope), Section 4. This work was produced with AI assistance (OpenAI Codex with GPT-6.3 Astra, and Anthropic Claude) under Mark Watson's direction and is machine-checked in Lean. It has not been peer reviewed. We searched arXiv and the table's pull requests and found no earlier upper bound below 7/4, but we make no priority claim beyond that.

## A six-slope family

Let $E\subseteq V\times V$ be a finite set in a real vector space, and let $b,s$ be nonzero reals. Write $L$ for the number of values of $x-y$ on $E$. If each of the forms

$$
x,\quad y,\quad (1-b)x-y,\quad (1+b)x-y,\quad bx+sy,\quad bx-sy
$$

takes at most $M$ values, then

$$
L^{184183}\le M^{322306},\qquad
\frac{322306}{184183}=\frac74-\frac{57}{736732}.
$$

The constant is one. This improves the exponent $7/4$ of Katz and Tao’s Theorem 3.3 for these fixed slopes. For $b=3,s=5$ the six slopes are $0,\infty,1/2,-1/4,5/3,-5/3$ in the convention of that theorem. For $b=1$, one form duplicates $y$ up to sign and five slopes suffice. [Katz and Tao, Theorem 3.3](https://arxiv.org/pdf/math/0102135#page=4)

The vector-space theorem is `KatzTao.Mid.six_vector`. The same file gives the scalar theorem `six_slope`, the five-slope specialization, and the fixed examples. [Lean statements](KatzTao/Slopes.lean)

## Build

```sh
lake exe cache get
lake build KatzTao
```

The project uses Lean 4.35.0 and pinned Mathlib ([lake-manifest.json](lake-manifest.json)).

## License

Apache 2.0.
