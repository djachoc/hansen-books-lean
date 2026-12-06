[Econometrics: records](../README.md) / [`ch29`](README.md)

### Result (29.5 full rank of ridge inverse)

**Depends on:** Definition (29.5 ridge regression estimator)

**Regime.** Deterministic; design matrix X and ridge parameter lambda > 0.

**Delivers.** Strict positivity of eigenvalues and full rank of X'X + lambda I_p.

**Statement.**
Thus all eigenvalues are bounded away from zero so $𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}$ is full rank and well-conditioned.

**Proof.**
To see how ${\lambda\gt0}$ ensures that the inverse problem is solved, use the spectral decomposition to write $𝑿^{\prime} 𝑿=𝑯^{\prime} 𝑫 𝑯$ where $𝑯$ is orthonormal and $𝑫=\mathop{\mathrm{diag}}\nolimits\left\lbrace r _ {1}, \ldots, r _ {p}\right\rbrace$ is a diagonal matrix with the eigenvalues $r _ {j}$ of $𝑿^{\prime} 𝑿$ on the diagonal. Set $\Lambda=\lambda 𝑰 _ {p}$. We can write

$$
    𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}=𝑯^{\prime} 𝑫 𝑯+\lambda 𝑯^{\prime} 𝑯=𝑯^{\prime}(𝑫+\Lambda) 𝑯
$$

which has strictly positive eigenvalues $r _ {j}+\lambda\gt0$.

**Note (addendum).** Mathematical completion: Assume $𝑿 \in ℝ^{n \times p}$ ($n, p \ge 1$, allowing $p \gt n$ and arbitrary $\mathop{\mathrm{rank}}\nolimits(𝑿) = r \le \min(n, p){}$) and ${\lambda \gt 0}$. Since $𝑿^{\prime}𝑿$ is real symmetric (`Theorem A.2`; Horn and Johnson (2012, Theorem 4.1.5)) and positive semidefinite ($b^{\prime}𝑿^{\prime}𝑿b = \Vert 𝑿b\Vert _ {2}^{2} \ge 0$ for all $b \in ℝ^{p}$), its eigenvalues satisfy $r _ {j} \ge 0$ ($j = 1, \dots, p$), with at least $p - \min(n, p)$ zero eigenvalues when $p \gt n$. Shifting by $\lambda 𝑰 _ {p}$ with ${\lambda \gt 0}$ makes every eigenvalue $r _ {j} + \lambda \ge \lambda \gt 0$, so $\det(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p}) = \prod _ {j=1}^{p}(r _ {j} + \lambda) \ge \lambda^{p} \gt 0$, $𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p}$ is symmetric positive definite (`Matrix.PosDef`), $\Vert(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p})^{-1}\Vert _ {2} \le \lambda^{-1}$, and its spectral condition number is $\kappa _ {2}(𝑿^{\prime}𝑿 + \lambda 𝑰 _ {p}) = (r _ {\max} + \lambda)/(r _ {\min} + \lambda) \le 1 + r _ {\max}/\lambda \lt \infty$. Under the singular value decomposition $𝑿 = 𝑼𝑺𝑽^{\prime}$ with nonzero singular values $d _ {1} \ge \dots \ge d _ {r} \gt 0$ ($r _ {j} = d _ {j}^{2}$ for $j \le r$), $\widehat{\beta} _ {\mathrm{ridge}} = \sum _ {j=1}^{r} \frac{d _ {j}}{d _ {j}^{2} + \lambda}(𝒖 _ {j}^{\prime}𝒀)𝒗 _ {j}$ and $𝑿\widehat{\beta} _ {\mathrm{ridge}} = \sum _ {j=1}^{r} \frac{d _ {j}^{2}}{d _ {j}^{2} + \lambda}(𝒖 _ {j}^{\prime}𝒀)𝒖 _ {j}$ apply Tikhonov filter factors $\frac{d _ {j}^{2}}{d _ {j}^{2} + \lambda} \in (0, 1)$. Strict positivity ${\lambda \gt 0}$ cannot be dropped when $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt p$: at $\lambda = 0$ with $n = 1, p = 2, 𝑿 = (1, 1)$, $𝑿^{\prime}𝑿$ has eigenvalue ${0}$ and is singular.

**Note.** The spectral decomposition argument immediately precedes the statement. Section 29.5 Ridge Regression. Source passage: Ch_29/Ch_29.md, lines 129-129; proof lines 122-128; manuscript p. 925.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/Ridge.lean#L17-L30)
