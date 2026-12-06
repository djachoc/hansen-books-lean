[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.24

**Depends on:** Definition (14.18 infinite-order autoregressive representation and polynomial roots), Definition (14.22 invertible lag polynomial), Definition (14.25 AR(p) process and companion matrix), Theorem 14.20, Result (Triangle Inequality B.1), hansen_2022_probabilitystatistics :: Theorem 1.10, hansen_2022_probabilitystatistics :: Theorem A.3

**Regime.** autoregressive polynomial alpha(z) = 1 - alpha_1 z - ... - alpha_p z^p with all roots r_j satisfying &#124;r_j&#124; > 1

**Delivers.** invertibility b(z) = alpha(z)^{-1} = sum\_{j=0}^infty b_j z^j with geometric-polynomial bound &#124;b_j&#124; <= (j+1)^p lambda^j and sum\_{j=0}^infty &#124;b_j&#124; < infty

**Statement.**
**Theorem 14.24** If all roots $r _ {j}$ of the autoregressive polynomial $\alpha(z)$ satisfy $\left\vert r _ {j}\right\vert\gt1$ then (14.41) holds with $\left\vert b _ {j}\right\vert \leq(j+1)^{p} \lambda^{j}$ and $\sum _ {j=0}^{\infty}\left\vert b _ {j}\right\vert\lt\infty$ where $\lambda=\max _ {1 \leq j \leq p}\left\vert r _ {j}^{-1}\right\vert\lt1$.

**Referenced equations:**

$$
    \alpha(\mathrm{L})=1-\alpha _ {1} \mathrm{\nobreakspace L}-\alpha _ {2} \mathrm{\nobreakspace L}^{2}-\cdots-\alpha _ {p} \mathrm{\nobreakspace L}^{p} . \qquad (14.39)
$$

$$
    b(z)=\alpha(z)^{-1}=\sum _ {j=0}^{\infty} b _ {j} z^{j} \qquad (14.41)
$$

**Proof.**
By the Fundamental Theorem of Algebra we can factor the autoregressive polynomial as $\alpha(z)=\prod _ {\ell=1}^{p}\left(1-\lambda _ {\ell} z\right)$ where $\lambda _ {\ell}=r _ {\ell}^{-1}$. By assumption $\left\vert\lambda _ {\ell}\right\vert\lt1$. Inverting the autoregressive polynomial we obtain

$$
    \begin{aligned}
    \alpha(z)^{-1} & =\prod _ {\ell=1}^{p}\left(1-\lambda _ {\ell} z\right)^{-1} \cr
    & =\prod _ {\ell=1}^{p}\left(\sum _ {j=0}^{\infty} \mkern0mu \lambda _ {\ell}^{j} z^{j}\right) \cr
    & =\sum _ {j=0}^{\infty}\left(\sum _ {i _ {1}+\cdots+i _ {p}=j} \lambda _ {1}^{i _ {1}} \cdots \lambda _ {p}^{i _ {p}}\right) z^{j} \cr
    & =\sum _ {j=0}^{\infty} b _ {j} z^{j}
    \end{aligned}
$$

with $b _ {j}=\sum _ {i _ {1}+\cdots+i _ {p}=j} \lambda _ {1}^{i _ {1}} \cdots \lambda _ {p}^{i _ {p}}$.

Using the triangle inequality and the stars and bars theorem (Theorem 1.10 of *Probability and Statistics for Economists*)

$$
    \begin{aligned}
    \left\vert b _ {j}\right\vert & \leq \sum _ {i _ {1}+\cdots+i _ {p}=j}\left\vert\lambda _ {1}\right\vert^{i _ {1}} \cdots\left\vert\lambda _ {p}\right\vert^{i _ {p}} \cr
    & \leq \sum _ {i _ {1}+\cdots+i _ {p}=j} \lambda^{j} \cr
    & \leq\binom{ p+j-1}{j} \lambda^{j} \cr
    & =\frac{(p+j-1)!}{(p-1)!j!} \lambda^{j} \cr
    & \leq(j+1)^{p} \lambda^{j}
    \end{aligned}
$$

as claimed. We next verify the convergence of $\sum _ {j=0}^{\infty}\left\vert b _ {j}\right\vert \leq \sum _ {j=0}^{\infty}(j+1)^{p} \lambda^{j}$. Note that

$$
    \lim _ {j \rightarrow \infty} \frac{(j+1)^{p} \lambda^{j}}{(j)^{p} \lambda^{j-1}}=\lambda\lt1 .
$$

By the ratio test (Theorem A.3.2 of *Probability and Statistics for Economists*) $\sum _ {j=0}^{\infty}(j+1)^{p} \lambda^{j}$ is convergent.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.24): Three technical completions make the printed proof on pp. 504–505 100% rigorous in Lean 4 (Brockwell and Davis (1991, Theorem 3.1.1), Horn and Johnson (2012, Theorem 5.6.12), Lütkepohl (2005, Proposition 2.1)): (1) *Non-diagonalizable companion matrices and* $\lambda = 0$: The printed stars-and-bars proof is complete (and gives the stated $\vert b _ j\vert \le (j+1)^p\lambda^j$); the following companion-matrix route is an alternative that gives only $\Vert 𝑨^k\Vert \le C\bar{\rho}^k$. Explicitly, writing the Jordan form $𝑨 = 𝑩\mathop{\mathrm{diag}}\nolimits(𝑱 _ j)𝑩^{-1}$ with $\text{size-}r _ j$ Jordan blocks $𝑱 _ j = \lambda _ j 𝑰 _ {r _ j} + 𝑵 _ j$ ($𝑵 _ j^{r _ j} = 𝟎$), by the binomial expansion $𝑱 _ j^k = \sum _ {s=0}^{\min(k, r _ j-1)} \binom{k}{s} \lambda _ j^{k-s} 𝑵 _ j^s$ ($k \ge 0$), letting $\rho _ \ast := \max _ {1 \le i \le p} \vert\lambda _ i\vert \lt 1$ (by `Theorem 14.23`) and choosing any $\bar{\rho} \in (\rho _ \ast, 1)$, since $\binom{k}{s} \rho _ \ast^{k-s} \bar{\rho}^{-k} \le k^{r _ j-1}(\rho _ \ast/\bar{\rho})^k \rho _ \ast^{-s} \to 0$ as $k \to \infty$ (and $𝑱 _ j^k = 𝟎$ for all $k \ge r _ j$ when $\lambda _ j = 0$!), there exists $C := \Vert 𝑩\Vert\thinspace\Vert 𝑩^{-1}\Vert\sup _ {k \ge 0} \Vert\mathop{\mathrm{diag}}\nolimits(𝑱 _ j^k)\bar{\rho}^{-k}\Vert \lt \infty$ such that $\Vert 𝑨^k\Vert \le C\bar{\rho}^k$ for all $k \ge 0$, whence $\sum _ {k=0}^\infty \Vert 𝑨^k\Vert \le \frac{C}{1 - \bar{\rho}} \lt \infty$ and $(𝑰 _ p - 𝑨)^{-1} = \sum _ {k=0}^\infty 𝑨^k$! (2) *Vector extension of `Theorem 14.3` and `Theorem 14.6`*: Because $\Vert 𝑨^k \widetilde{e} _ {t-k}\Vert \le \Vert 𝑨^k\Vert\thinspace\vert e _ {t-k}\vert$ with $𝔼\vert e _ {t-k}\vert = 𝔼\vert e _ 0\vert \lt \infty$ and $\sum _ {k=0}^\infty \Vert 𝑨^k\Vert \lt \infty$, Tonelli's theorem gives $𝔼\big[\sum _ {k=0}^\infty \Vert 𝑨^k \widetilde{e} _ {t-k}\Vert\big] \le \frac{C𝔼\vert e _ 0\vert}{1 - \bar{\rho}} \lt \infty$, so $\widetilde{Y} _ t := (𝑰 _ p - 𝑨)^{-1}\widetilde{a} + \sum _ {k=0}^\infty 𝑨^k \widetilde{e} _ {t-k}$ converges absolutely on a shift-invariant full-measure set $\Omega^\ast$ ($ℙ(\Omega^\ast) = 1$) and in $L^1(\Omega; ℝ^p)$, satisfies $\widetilde{Y} _ t = \widetilde{a} + 𝑨\widetilde{Y} _ {t-1} + \widetilde{e} _ t$ on $\Omega^\ast$, and has first coordinate $Y _ t = e _ 1'\widetilde{Y} _ t = \frac{\alpha _ 0}{1 - \alpha _ 1 - \cdots - \alpha _ p} + \sum _ {k=0}^\infty (e _ 1'𝑨^k e _ 1)e _ {t-k}$, which is strictly stationary and ergodic by `Theorem 14.6` (using $(𝑰 _ p - 𝑨)𝟏 _ p\mu = \widetilde{a}$ for $\mu = \frac{\alpha _ 0}{\alpha(1)}$ since rows $2, \dots, p$ of $(𝑰 _ p - 𝑨)𝟏 _ p$ vanish). (3) *Uniqueness among all strictly stationary solutions*: If $(\widehat{Y} _ t) _ {t \in ℤ}$ is ANY strictly stationary solution of (14.38) (even without moment assumptions on $\widehat{Y} _ t$), stacking $\widehat{Z} _ t := (\widehat{Y} _ t, \dots, \widehat{Y} _ {t-p+1})'$ gives $\widehat{Z} _ t - \widetilde{Y} _ t = 𝑨^{N+1}(\widehat{Z} _ {t-N-1} - \widetilde{Y} _ {t-N-1})$ for all $N \ge 0$; since $\Vert\widehat{Z} _ {t-N-1}\Vert + \Vert\widetilde{Y} _ {t-N-1}\Vert = O _ p(1)$ by marginal stationarity and $\Vert 𝑨^{N+1}\Vert \le C\bar{\rho}^{N+1} \to 0$, we obtain $\widehat{Z} _ t = \widetilde{Y} _ t$ $ℙ$-a.s., proving $ℙ(\forall t \in ℤ,\thinspace \widehat{Y} _ t = Y _ t) = 1$.

**Note.** Section 14.25 AR(p) Processes. Source passage: Ch_14/Ch_14.md, lines 1135-1135; proof lines 2609-2640; manuscript p. 475.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/StableLagPolynomial.lean#L115-L149). Also: [`theorem_14_24_arPoly`](../../../lean/Hansen_METRICS/Ch14/StableLagPolynomialAR.lean#L101-L130)
