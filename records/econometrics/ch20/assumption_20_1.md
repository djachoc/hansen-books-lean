[Econometrics: records](../README.md) / [`ch20`](README.md)

### Assumption 20.1

**Depends on:** Definition (20.7 series weight functions and kernel representation), Definition (20.9 normalized regressor length)

**Regime.** eigenvalue lower bound lambda_min(Q_K) >= lambda_underline > 0 and dimension growth condition zeta_K^2 log(K) / n -> 0 as n, K -> infinity

**Statement.**
**Assumption 20.1**

1. $\lambda _ {\text {min }}\left(𝑸 _ {K}\right) \geq \underline{\lambda}\gt0$
2. $\zeta _ {K}^{2} \log (K) / n \rightarrow 0$ as $n, K \rightarrow \infty$.

**Note (addendum).** Mathematical completion: In Part 1, writing $\lambda _ {\min}(𝑸 _ {K}) \ge \underline{\lambda} \gt 0$ along the coordinate choice $X _ {K}$ suffices for `Theorem 20.4`–`Theorem 20.10` even when $\underline{\lambda}$ decays with $K$ in raw monomials, because every series functional is invariant to orthonormalizing $X _ {K} \mapsto \widetilde{X} _ {K} = 𝑸 _ {K}^{-1/2}X _ {K}$ (`Definition (20.2 basis transformations and linear series expansion)`), which requires only $\det(𝑸 _ {K}) \gt 0$ for each finite $K \ge 1$ (whereas requiring uniform $\inf _ {K}\lambda _ {\min}(𝑸 _ {K}) \ge \underline{\lambda} \gt 0$ in the untransformed basis holds for orthonormalized Legendre or rescaled $K^{1/2}B _ {j,p+1}$ B-splines under $\inf _ {x \in S}f(x) \gt 0$, not raw powers $x^{j}$ on $[0, 1]$ where $\lambda _ {\min}(H _ {K}) \asymp (1 + \sqrt{2})^{-4K}\sqrt{K} \to 0$). In Part 2, $\frac{\zeta _ {K}^{2}\log K}{n} \to 0$ implicitly assumes $K = K _ {n} \to \infty$ as $n \to \infty$ (or replaces $\log K$ by $\log(\max(K, 2))$, since at $K = 1$ we have $\log 1 = 0$, though at fixed $K = 1$ the ordinary WLLN `Theorem 6.1` already gives $\widetilde{𝑸} _ {1} \xrightarrow{p} 1$ under $𝔼[X _ {1}^{2}] \lt \infty$). Since $\zeta _ {K}^{2} \ge K$ (`Definition (20.9 normalized regressor length)`), Part 2 always implies $\frac{K\log K}{n} \to 0$ and $\frac{K}{n} \to 0$; under `Theorem 20.3` it translates to $\frac{K^{2}\log K}{n} \to 0$ for polynomials versus $\frac{K\log K}{n} \to 0$ for quasi-uniform splines.

**Note.** By Theorem 20.3 (misreferenced as Theorem 20.2 in the prose commentary below the box), part 2 holds on compact support with positive density if $K^2 \log(K) / n \rightarrow 0$ for polynomials and $K \log(K) / n \rightarrow 0$ for splines. A footnote notes that part 1 only needs to hold after a nonsingular basis rotation $𝑩 _ K X _ K$. Section 20.10 Matrix Convergence. Source passage: Ch_20/Ch_20.md, lines 427-430; manuscript p. 719.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch20/SeriesProjections.lean#L77-L85)
