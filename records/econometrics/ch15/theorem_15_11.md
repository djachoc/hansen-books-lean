[Econometrics: records](../README.md) / [`ch15`](README.md)

### Theorem 15.11

**Depends on:** Definition (15.8 VAR multivariate regression notation), Definition (15.9 VAR least squares estimator), Definition (15.10 vectorized VAR coefficient notation)

**Regime.** strictly stationary and ergodic Y_t with E&#124;&#124;Y_t&#124;&#124;^r < infty for some r > 4 and mixing coefficients satisfying sum\_{l=1}^infty alpha(l)^{1-4/r} < infty

**Delivers.** asymptotic normality sqrt(n)(a_hat - a) ->\_d N(0, V) around the linear projection vector a with long-run sandwich covariance V = (I_m otimes Q^{-1}) Omega (I_m otimes Q^{-1})

**Statement.**
**Theorem 15.11** Assume that $Y _ {t}$ is strictly stationary, ergodic, and for some $r\gt$ 4, $𝔼\left\Vert Y _ {t}\right\Vert^{r}\lt\infty$ and the mixing coefficients satisfy $\sum _ {\ell=1}^{\infty} \alpha(\ell)^{1-4 / r}\lt\infty$. Let $a$ be the projection coefficient vector and $e _ {t}$ the projection error. Then as $n \rightarrow \infty$, $\sqrt{n}(\widehat{a}-a) \xrightarrow[d]{ } \mathrm{N}(0, 𝑽)$ where

$$
    \begin{aligned}
    & 𝑽=\left(𝑰 _ {m} \otimes 𝑸^{-1}\right) \Omega\left(𝑰 _ {m} \otimes 𝑸^{-1}\right) \cr
    & 𝑸=𝔼\left[X _ {t} X _ {t}^{\prime}\right] \cr
    & \Omega=\sum _ {\ell=-\infty}^{\infty} 𝔼\left[e _ {t-\ell} e _ {t}^{\prime} \otimes X _ {t-\ell} X _ {t}^{\prime}\right] .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 15.11): Note a critical omitted hypothesis in the printed statement: one must assume $𝑸 = 𝔼[X _ t X _ t^{\prime}] \gt 0$ (which follows from ${0 \lt \Sigma \lt \infty}$ by `Theorem 15.8`, as explicitly included in `Theorem 15.13`; without $𝑸 \gt 0$, e.g., i.i.d. $Y _ t = (Z _ t, Z _ t)^{\prime}$ with $Z _ t \sim \mathrm{N}(0, 1)$, all stated moment and mixing conditions hold with $\alpha(\ell) = 0$ for ${\ell \ge 1}$, yet $𝑸$ is singular and neither $a$ nor $𝑸^{-1}$ exists). *Proof* (under $𝑸 \gt 0$): Since $r \gt 4$, $𝔼\Vert Y _ t\Vert _ 2^2 \le (𝔼\Vert Y _ t\Vert _ 2^r)^{2/r} \lt \infty$, so $𝑨 = 𝑸^{-1}𝔼[X _ t Y _ t^{\prime}]$, $a = \mathop{\mathrm{vec}}\nolimits(𝑨)$, and $e _ t = Y _ t - 𝑨^{\prime}X _ t$ are well-defined with $𝔼[X _ t e _ t^{\prime}] = 𝟎$. By `Result (Minkowski's Inequality B.34)`, $𝔼\Vert X _ t\Vert _ 2^r \lt \infty$ and $𝔼\Vert e _ t\Vert _ 2^r \le (\Vert Y _ t\Vert _ {L^r} + \Vert 𝑨^{\prime}\Vert _ 2\Vert X _ t\Vert _ {L^r})^r \lt \infty$. Set $u _ t := e _ t \otimes X _ t = \mathop{\mathrm{vec}}\nolimits(X _ t e _ t^{\prime}) \in ℝ^{m(mp+1)}$, so $𝔼[u _ t] = 𝟎$. By Cauchy-Schwarz, $𝔼\Vert u _ t\Vert _ 2^{r/2} = 𝔼[\Vert e _ t\Vert _ 2^{r/2}\Vert X _ t\Vert _ 2^{r/2}] \le (𝔼\Vert e _ t\Vert _ 2^r 𝔼\Vert X _ t\Vert _ 2^r)^{1/2} \lt \infty$ with exponent $s := r/2 \gt 2$. Because $u _ t$ is a fixed Borel-measurable function of the finite block $(Y _ t, Y _ {t-1}, \dots, Y _ {t-p})$, $(u _ t) _ {t \in ℤ}$ is strictly stationary and ergodic (`Theorem 14.5`), and its strong mixing coefficients $\alpha _ u(\ell)$ satisfy $\alpha _ u(\ell) \le \alpha(\ell - p)$ for all $\ell \ge p$ (`Theorem 14.12`). Hence $\sum _ {\ell=0}^{\infty} \alpha _ u(\ell)^{1 - 2/s} = \sum _ {\ell=0}^{p} \alpha _ u(\ell)^{1 - 4/r} + \sum _ {\ell=p+1}^{\infty} \alpha _ u(\ell)^{1 - 4/r} \le (p + 1) + \sum _ {k=1}^{\infty} \alpha(k)^{1 - 4/r} \lt \infty$. Applying the multivariate mixing CLT (`Theorem 14.15` with moment exponent $s = r/2 \gt 2$ and Cramér-Wold `hansen_2022_probabilitystatistics :: Theorem 8.4`) establishes absolute summability of $\Omega = \sum _ {\ell=-\infty}^{\infty} 𝔼[u _ {t-\ell}u _ t^{\prime}] = \sum _ {\ell=-\infty}^{\infty} 𝔼[e _ {t-\ell}e _ t^{\prime} \otimes X _ {t-\ell}X _ t^{\prime}] \ge 0$ (`Theorem A.7`) and $\frac{1}{\sqrt{n}}\sum _ {t=1}^n u _ t \xrightarrow{d} \mathrm{N}(0, \Omega)$. Meanwhile `Theorem 14.9` and `Theorem 6.6` give $\widehat{𝑸} = \frac{1}{n}\sum _ {t=1}^n X _ t X _ t^{\prime} \xrightarrow{p} 𝑸 \gt 0$ and $(𝑰 _ m \otimes \widehat{𝑸}^{-1}) \xrightarrow{p} (𝑰 _ m \otimes 𝑸^{-1})$, so Slutsky's theorem (`Theorem 6.7`) yields $\sqrt{n}(\widehat{a} - a) = (𝑰 _ m \otimes \widehat{𝑸}^{-1})(\frac{1}{\sqrt{n}}\sum _ {t=1}^n u _ t) \xrightarrow{d} \mathrm{N}(0, (𝑰 _ m \otimes 𝑸^{-1})\Omega(𝑰 _ m \otimes 𝑸^{-1}))$.

**Note.** Section 15.10 Asymptotic Distribution. Source passage: Ch_15/Ch_15.md, lines 400-408; manuscript p. 520.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch15/VARMixingLimits.lean#L406-L471). Also: [`theorem_15_11`](../../../lean/Hansen_METRICS/Ch15/VARMixingLimits.lean#L177-L245)
