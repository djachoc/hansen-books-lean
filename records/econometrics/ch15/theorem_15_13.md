[Econometrics: records](../README.md) / [`ch15`](README.md)

### Theorem 15.13

**Depends on:** Theorem 15.11, Definition (15.14 h-step predictive VAR), Definition (15.14 least squares predictive VAR estimator)

**Regime.** strictly stationary and ergodic Y_t with Sigma > 0, E&#124;&#124;Y_t&#124;&#124;^r < infty for some r > 4, and mixing coefficients satisfying sum\_{l=1}^infty alpha(l)^{1-4/r} < infty

**Delivers.** asymptotic normality sqrt(n)(b_hat - b) ->\_d N(0, V) for the h-step predictive regression estimator with long-run sandwich covariance V = (I_m otimes Q^{-1}) Omega (I_m otimes Q^{-1})

**Statement.**
**Theorem 15.13** If $Y _ {t}$ is strictly stationary, ergodic, ${\Sigma\gt0}$, and for some $r\gt4$, $𝔼\left\Vert Y _ {t}\right\Vert^{r}\lt\infty$ and the mixing coefficients satisfy $\sum _ {\ell=1}^{\infty} \alpha(\ell)^{1-4 / r}\lt\infty$, then as $n \rightarrow$ $\infty, \sqrt{n}(\hat{b}-b) \xrightarrow[d]{ } \mathrm{N}(0, 𝑽)$ where

$$
    \begin{aligned}
    & 𝑽=\left(𝑰 _ {m} \otimes 𝑸^{-1}\right) \Omega\left(𝑰 _ {m} \otimes 𝑸^{-1}\right) \cr
    & 𝑸=𝔼\left[X _ {t} X _ {t}^{\prime}\right] \cr
    & \Omega=\sum _ {\ell=-\infty}^{\infty} 𝔼\left[\left(\widehat{u} _ {t-\ell} \otimes X _ {t-\ell}\right)\left(\widehat{u} _ {t}^{\prime} \otimes X _ {t}^{\prime}\right)\right] .
    \end{aligned}
$$

**Referenced equations:**

$$
    Y _ {t+h}=b _ {0}+𝑩 _ {1} Y _ {t}+\cdots+𝑩 _ {p} Y _ {t-p+1}+u _ {t} . \qquad (15.12)
$$

$$
    Y _ {t+h}=\widehat{b} _ {0}+\widehat{𝑩} _ {1} Y _ {t}+\cdots+\widehat{𝑩} _ {p} Y _ {t-p+1}+\widehat{u} _ {t} . \qquad (15.13)
$$

**Proof.** Not proved in source. Preceding the statement, the book says: "For a distributional theory we can apply Theorem 15.11."

**Note (printed slip).** In the display for the population matrix $\Omega$, the summand prints least squares residuals $\widehat{u} _ {t-\ell}$ and $\widehat{u} _ t^{\prime}$; read population projection errors $u _ {t-\ell}$ and $u _ t^{\prime}$.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 15.13): Here $X _ t := (1, Y _ t^{\prime}, \dots, Y _ {t-p+1}^{\prime})^{\prime} \in ℝ^{mp+1}$ ($h \ge 1, p \ge 1$), $𝑩 := [b _ 0, 𝑩 _ 1, \dots, 𝑩 _ p]^{\prime} = 𝑸^{-1}𝔼[X _ t Y _ {t+h}^{\prime}]$, $b := \mathop{\mathrm{vec}}\nolimits(𝑩)$, and $u _ t := Y _ {t+h} - 𝑩^{\prime}X _ t$ is the population projection error satisfying $𝔼[X _ t u _ t^{\prime}] = 𝟎$ (correcting $\widehat{u}$ to $u$ in $\Omega$, per the printed-slip note). *Proof*: Since $r \gt 4$, $𝔼\Vert Y _ t\Vert _ 2^2 \le (𝔼\Vert Y _ t\Vert _ 2^r)^{2/r} \lt \infty$. By strict stationarity, $𝑸 = 𝔼[X _ t X _ t^{\prime}] = 𝔼[X _ {t-1,\mathrm{VAR}}X _ {t-1,\mathrm{VAR}}^{\prime}]$, so ${\Sigma \gt 0}$ implies $𝑸 \gt 0$ by `Theorem 15.8` (with $\Sigma$ finite by $𝔼\Vert Y _ t\Vert _ 2^2 \lt \infty$). Define $v _ t := u _ t \otimes X _ t = \mathop{\mathrm{vec}}\nolimits(X _ t u _ t^{\prime}) \in ℝ^{m(mp+1)}$, so $𝔼[v _ t] = 𝟎$. By `Result (Minkowski's Inequality B.34)` and Cauchy-Schwarz, $𝔼\Vert X _ t\Vert _ 2^r \lt \infty$, $𝔼\Vert u _ t\Vert _ 2^r \lt \infty$, and $𝔼\Vert v _ t\Vert _ 2^{r/2} \le (𝔼\Vert u _ t\Vert _ 2^r 𝔼\Vert X _ t\Vert _ 2^r)^{1/2} \lt \infty$ with $s := r/2 \gt 2$. Because $v _ t$ is a fixed Borel-measurable function of the $(h + p)$-period window $(Y _ {t+h}, Y _ {t+h-1}, \dots, Y _ {t-p+1})$, $(v _ t) _ {t \in ℤ}$ is strictly stationary and ergodic (`Theorem 14.5`) with strong mixing coefficients satisfying $\alpha _ v(\ell) \le \alpha(\ell - h - p + 1)$ for all $\ell \ge h + p$ (`Theorem 14.12`), whence $\sum _ {\ell=0}^{\infty} \alpha _ v(\ell)^{1 - 2/s} \le (h + p) + \sum _ {k=1}^{\infty} \alpha(k)^{1 - 4/r} \lt \infty$. Applying `Theorem 14.15` (with exponent $s = r/2 \gt 2$ and `hansen_2022_probabilitystatistics :: Theorem 8.4`) gives absolute convergence of $\Omega = \sum _ {\ell=-\infty}^{\infty} 𝔼[v _ {t-\ell}v _ t^{\prime}] = \sum _ {\ell=-\infty}^{\infty} 𝔼[(u _ {t-\ell} \otimes X _ {t-\ell})(u _ t^{\prime} \otimes X _ t^{\prime})]$ and $\frac{1}{\sqrt{n}}\sum _ {t=1}^n v _ t \xrightarrow{d} \mathrm{N}(0, \Omega)$. Meanwhile $\widehat{𝑸} := \frac{1}{n}\sum _ {t=1}^n X _ t X _ t^{\prime} \xrightarrow{p} 𝑸 \gt 0$ (`Theorem 14.9`), so $(𝑰 _ m \otimes \widehat{𝑸}^{-1}) \xrightarrow{p} (𝑰 _ m \otimes 𝑸^{-1})$ (`Theorem 6.6`), and Slutsky's theorem (`Theorem 6.7`) yields $\sqrt{n}(\widehat{b} - b) = (𝑰 _ m \otimes \widehat{𝑸}^{-1})(\frac{1}{\sqrt{n}}\sum _ {t=1}^n v _ t) \xrightarrow{d} \mathrm{N}(0, (𝑰 _ m \otimes 𝑸^{-1})\Omega(𝑰 _ m \otimes 𝑸^{-1}))$. When $Y _ t$ is a true $\mathop{\mathrm{VAR}}\nolimits(p)$ with MDS innovations $𝔼[e _ t \mid ℱ _ {t-1}] = 0$, $u _ t = \sum _ {k=0}^{h-1} \Theta _ k e _ {t+h-k}$ satisfies $𝔼[u _ t \mid ℱ _ t] = 0$, so for every $\ell \ge h$, $(u _ {t-\ell}, X _ {t-\ell}, X _ t)$ is $ℱ _ t$-measurable and $𝔼[v _ {t-\ell}v _ t^{\prime}] = 𝟎$, truncating $\Omega$ to $\vert\ell\vert \le h - 1$.

**Note.** Section 15.14 Predictive Regressions. Source passage: Ch_15/Ch_15.md, lines 520-528; manuscript p. 524.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch15/VARMixingLimits.lean#L330-L402). Also: [`theorem_15_13`](../../../lean/Hansen_METRICS/Ch15/VARMixingLimits.lean#L249-L326)
