[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.32

**Depends on:** Definition 14.2, Definition (14.7 ergodicity), Definition (14.12 strong mixing and beta-mixing), Definition (14.13 long-run variance), Definition (14.29 AR(p) linear projection form), Definition (14.30 least squares estimator of AR(p) model), Theorem 14.15, Theorem 14.28

**Regime.** strictly stationary and ergodic scalar Y_t with E&#124;Y_t&#124;^r < infty for some r > 4 and strong mixing coefficients satisfying sum\_{ell=1}^infty alpha(ell)^{1-4/r} < infty; best linear projection AR(p) coefficients alpha in (14.46)

**Delivers.** convergence of score long-run variance Omega = sum\_{ell=-infty}^infty E[X\_{t-ell} X_t' e_t e\_{t-ell}] and asymptotic normality sqrt(n)(alpha_hat - alpha) ->\_d N(0, Q^{-1} Omega Q^{-1})

**Statement.**
**Theorem 14.32** Assume that $Y _ {t}$ is strictly stationary, ergodic, and for some $r\gt$ 4, $𝔼\left\vert Y _ {t}\right\vert^{r}\lt\infty$ and the mixing coefficients satisfy $\sum _ {\ell=1}^{\infty} \alpha(\ell)^{1-4 / r}\lt\infty$. Let $\alpha$ be defined as the best linear projection coefficients (14.46) from an AR(p) model with projection errors $e _ {t}$. Let $\widehat{\alpha}$ be the least squares estimator of $\alpha$. Then

$$
    \Omega=\sum _ {\ell=-\infty}^{\infty} 𝔼\left[X _ {t-\ell} X _ {t}^{\prime} e _ {t} e _ {t-\ell}\right]
$$

is convergent and $\sqrt{n}(\widehat{\alpha}-\alpha) \xrightarrow[d]{ } \mathrm{N}(0, 𝑽)$ as $n \rightarrow \infty$, where $𝑽=𝑸^{-1} \Omega 𝑸^{-1}$.

**Referenced equations:**

$$
    \alpha=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1}\left(𝔼\left[X _ {t} Y _ {t}\right]\right) . \qquad (14.46)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.32): Note first an implicit non-degeneracy hypothesis required for $𝑸 = 𝔼[X _ t X _ t'] \gt 0$ to be invertible: when $p = 0$ ($X _ t = 1$), $𝑸 = [1] \gt 0$ always holds, whereas when $p \ge 1$, invertibility of $𝑸$ requires $(Y _ t) _ {t \in ℤ}$ not to be purely deterministic ($\sigma _ {\mathrm{Wold}}^2 = 𝔼[(Y _ t - 𝒫 _ {t-1}[Y _ t])^2] \gt 0$, `Theorem 14.27`; e.g., if $Y _ t \equiv \mu$ is constant, $𝑸$ has rank $1 \lt p + 1$!). *Complete proof* (under strict stationarity, $\sigma _ {\mathrm{Wold}}^2 \gt 0$ when $p \ge 1$, $𝔼\vert Y _ t\vert^r \lt \infty$ for some $r \gt 4$, and $\sum _ {\ell=1}^\infty \alpha _ Y(\ell)^{1 - 4/r} \lt \infty$): (1) Because $\sum _ {\ell=1}^\infty \alpha _ Y(\ell)^{1 - 4/r} \lt \infty$ implies $\lim _ {\ell \to \infty} \alpha _ Y(\ell) = 0$, $(Y _ t) _ {t \in ℤ}$ is ergodic by `Theorem 14.8`, and $𝔼\vert Y _ t\vert^r \lt \infty$ ($r \gt 4$) implies $𝔼[Y _ t^2] \lt \infty$ by Lyapunov's inequality. By `Theorem 14.27` and `Theorem 14.29`, $𝑸 = 𝔼[X _ t X _ t'] \gt 0$ is invertible, $\alpha = 𝑸^{-1}𝔼[X _ t Y _ t]$ is uniquely defined with $𝔼[X _ t e _ t] = 0$, and $\widehat{𝑸} = \frac{1}{n}\sum _ {t=p}^n X _ t X _ t' \xrightarrow{p} 𝑸$. (2) Define $u _ t := X _ t e _ t = X _ t(Y _ t - X _ t'\alpha) \in ℝ^{p+1}$ for all $t \in ℤ$. Because $u _ t = g(Y _ t, Y _ {t-1}, \dots, Y _ {t-p})$ is a Borel-measurable function of $p + 1$ lags of $Y _ t$, $(u _ t) _ {t \in ℤ}$ is strictly stationary (`Theorem 14.2`) with $𝔼[u _ t] = 0$, and `Theorem 14.12` gives $\alpha _ u(\ell) \le \alpha _ Y(\ell - p)$ for all $\ell \ge p + 1$. (3) Set $s := r/2 \gt 2$. By Cauchy-Schwarz and Minkowski's inequality in $L^r$, $(𝔼\Vert u _ t\Vert^s)^{1/s} = (𝔼[\Vert X _ t\Vert^{r/2}\vert e _ t\vert^{r/2}])^{2/r} \le (𝔼\Vert X _ t\Vert^r)^{1/r}(𝔼\vert e _ t\vert^r)^{1/r} \lt \infty$ (since $\Vert X _ t\Vert _ r \le 1 + p\Vert Y _ 0\Vert _ r \lt \infty$ and $\Vert e _ t\Vert _ r \le \vert\alpha _ 0\vert + (1 + \sum _ {j=1}^p \vert\alpha _ j\vert)\Vert Y _ 0\Vert _ r \lt \infty$). Moreover, $1 - \frac{2}{s} = 1 - \frac{4}{r} \gt 0$, so $\sum _ {\ell=1}^\infty \alpha _ u(\ell)^{1 - 2/s} \le p 4^{-(1 - 4/r)} + \sum _ {m=1}^\infty \alpha _ Y(m)^{1 - 4/r} \lt \infty$! (4) Therefore $(u _ t) _ {t \in ℤ}$ satisfies all hypotheses of the multivariate mixing CLT (`Theorem 14.15` with exponent $s = r/2 \gt 2$), yielding absolute summability $\sum _ {\ell=-\infty}^\infty \Vert 𝔼[u _ t u _ {t-\ell}']\Vert _ F \lt \infty$ (so $\Omega = \sum _ {\ell=-\infty}^\infty 𝔼[X _ t e _ t e _ {t-\ell} X _ {t-\ell}'] \ge 0$ converges absolutely) and $(n - p + 1)^{-1/2}\sum _ {t=p}^n X _ t e _ t \xrightarrow{d} \mathrm{N}(0, \Omega)$. Multiplying by $\sqrt{\frac{n-p+1}{n}} \to 1$ and pre-multiplying by $\widehat{𝑸}^{-1} \xrightarrow{p} 𝑸^{-1}$ via Slutsky's theorem / `Theorem 6.7` concludes $\sqrt{n}(\widehat{\alpha} - \alpha) = \widehat{𝑸}^{-1}\big(n^{-1/2}\sum _ {t=p}^n X _ t e _ t\big) \xrightarrow{d} \mathrm{N}(0, 𝑸^{-1}\Omega 𝑸^{-1})$.

**Note.** Section 14.33 Asymptotic Distribution Under General Dependence. Source passage: Ch_14/Ch_14.md, lines 1479-1485; manuscript p. 482.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/MixingAutoregression.lean#L27-L120)
