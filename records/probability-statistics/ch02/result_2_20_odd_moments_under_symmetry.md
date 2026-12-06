[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Result (2.20 odd moments under symmetry)

**Depends on:** Definition (2.20 symmetric distribution), Definition 2.18, Definition 2.12

**Regime.** Distribution symmetric about zero with a finite odd moment.

**Delivers.** The odd moment equals zero.

**Statement.**
If a distribution is symmetric about zero then all finite odd moments are zero (if the moment is finite).

**Proof.**
To see this let $m$ be odd. Then

$$
    𝔼\left[X^{m}\right]=\int _ {-\infty}^{\infty} x^{m} f(x) d x=\int _ {0}^{\infty} x^{m} f(x) d x+\int _ {-\infty}^{0} x^{m} f(x) d x .
$$

For the integral from $-\infty$ to 0 make the change-of-variables $x=-t$. Then the right hand side equals

$$
    \int _ {0}^{\infty} x^{m} f(x) d x+\int _ {0}^{\infty}(-t)^{m} f(-t) d t=\int _ {0}^{\infty} x^{m} f(x) d x-\int _ {0}^{\infty} t^{m} f(t) d t=0
$$

where the first equality uses the symmetry property. The second equality holds if the moment is finite. This last step is subtle and easy to miss. If $𝔼\vert X\vert^{m}=\infty$ then the last step is

$$
    𝔼\left[X^{m}\right]=\infty-\infty \neq 0 .
$$

In this case $𝔼\left[X^{m}\right]$ is undefined.

**Note (addendum).** Mathematical completion: Although the statement applies to *any* distribution symmetric about zero ($-X \stackrel{d}{=} X$, including discrete, singular, and mixed laws), the printed proof assumes $X$ has a density $f(x)$. A one-line proof valid for every symmetric distribution with $𝔼\vert X\vert^{m} \lt \infty$ ($m \ge 1$ an odd integer) uses equality in distribution (`Measure.map` invariance in Mathlib; Bass (2024, Proposition 21.3)) and linearity of expectation: since $(-x)^{m} = -x^{m}$, $𝔼[X^{m}] = 𝔼[(-X)^{m}] = 𝔼[-X^{m}] = -𝔼[X^{m}]$, and since $𝔼[X^{m}] \in ℝ$ is finite, $2𝔼[X^{m}] = 0$ yields $𝔼[X^{m}] = 0$ (which also forces $\mu _ {m} = 𝔼[(X - 𝔼[X])^{m}] = 𝔼[X^{m}] = 0$ since $𝔼[X] = 0$ from the $m = 1$ case).

**Note.** The source splits the expectation into two integrals and concludes by discussing the case in which the moment is undefined. Section 2.20 Symmetric Distributions. Source passage: Ch_02/Ch_02.md, lines 1002-1002; proof lines 1003-1021; manuscript p. 45.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/MomentsAndInequalities.lean#L262-L276)
