[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.26

**Depends on:** Definition (14.12 strong mixing and beta-mixing), Definition (14.18 infinite-order autoregressive representation and polynomial roots), Definition (14.21 infinite-order moving average process), Definition (14.25 AR(p) process and companion matrix)

**Regime.** linear process Y_t = mu + sum\_{j=0}^infty theta_j e\_{t-j} with i.i.d. e_t satisfying E&#124;e_t&#124;^r < infty (r > 0) and L^1-Lipschitz density (14.44), roots of theta(z) outside the unit circle, sum\_{j=0}^infty &#124;theta_j&#124; < infty, and sum\_{k=1}^infty (sum\_{j=k}^infty &#124;theta_j&#124;)^{r/(1+r)} < infty

**Delivers.** explicit upper bound on alpha(ell) <= 4 beta(ell) and both beta-mixing (absolute regularity) and strong mixing of Y_t

**Statement.**
**Theorem 14.26** Suppose that $Y _ {t}=\mu+\sum _ {j=0}^{\infty} \theta _ {j} e _ {t-j}$ satisfies the following conditions:

1. $e _ {t}$ is i.i.d. with $𝔼\left\vert e _ {t}\right\vert^{r}\lt\infty$ for some $r\gt0$ and density $f(x)$ which satisfies

$$
    \int _ {-\infty}^{\infty}\vert f(x-u)-f(x)\vert d x \leq C\vert u\vert \qquad (14.44)
$$

for some $C\lt\infty$.

2. All roots of $\theta(z)=0$ lie outside the unit circle and $\sum _ {j=0}^{\infty}\left\vert\theta _ {j}\right\vert\lt\infty$.
3. $\sum _ {k=1}^{\infty}\left(\sum _ {j=k}^{\infty}\left\vert\theta _ {j}\right\vert\right)^{r /(1+r)}\lt\infty$.
Then for some $B\lt\infty$

$$
    \alpha(\ell) \leq 4 \beta(\ell) \leq B \sum _ {k=\ell}^{\infty}\left(\sum _ {j=k}^{\infty}\left\vert\theta _ {j}\right\vert\right)^{r /(1+r)}
$$

and $Y _ {t}$ is absolutely regular and strong mixing.

**Proof.** Not proved in source. Attributed in the text to Pham and Tran (1985).

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.26): This fundamental mixing bound for linear and $\mathop{\mathrm{ARMA}}\nolimits$ processes is due to Pham and Tran (1985, Theorem 2.1) (see also Gorodetskii (1977), Chanda (1974), and Davidson (1994, Theorem 14.9)). Three essential precision points are needed for Lean 4 formalization: (1) *Exponent regime* $r \ge 1$ *vs* $0 \lt r \lt 1$ *in `Theorem 14.26`(1)*: In Pham and Tran (1985, Theorem 2.1), the tail bound on the absolute regularity ($\beta$-mixing, hence $2\alpha(\ell) \le \beta(\ell){}$) coefficient of $Y _ t = \mu + \sum _ {j=0}^\infty \theta _ j e _ {t-j}$ under $\int _ {-\infty}^\infty \vert f(x) - f(x - u)\vert\thinspace dx \le C\vert u\vert$ (satisfied whenever $f \in W^{1,1}(ℝ)$ is absolutely continuous with $\int _ {-\infty}^\infty \vert f'(x)\vert\thinspace dx \lt \infty$, e.g., Gaussian, $\text{Student-}t$, logistic, Laplace, or Gamma densities with shape $k \gt 1$; for shape $k \lt 1$, (14.44) fails because $\int _ {-\infty}^{\infty}\vert f(x - u) - f(x)\vert\thinspace dx \ge \int _ {0}^{u} f(x)\thinspace dx \asymp u^{k}$ as $u \downarrow 0$) requires two conditions: (i) a non-cancellation / invertibility root condition $\sum _ {j=0}^\infty \theta _ j z^j \ne 0$ on $\vert z\vert \le 1$ when bounding Markovian state transitions (or for general linear processes, Gorodetskii (1977) / Davidson (1994, Theorem 14.9)), and (ii) moment decay depending on whether $r \ge 1$ or $0 \lt r \lt 1$. Specifically, for $r \ge 1$, Minkowski's inequality on $R _ {t,k} = \sum _ {j=k}^\infty \theta _ j e _ {t-j}$ gives $(𝔼\vert R _ {t,k}\vert^r)^{1/r} \le \Vert e _ 0\Vert _ r \sum _ {j=k}^\infty \vert\theta _ j\vert$, whereas for $0 \lt r \lt 1$, $\vert a + b\vert^r \le \vert a\vert^r + \vert b\vert^r$ is subadditive rather than convex ($(\sum \vert\theta _ j\vert)^r \le \sum \vert\theta _ j\vert^r$, the reverse inequality!), so for $0 \lt r \lt 1$ the summability condition in Pham and Tran (1985, Theorem 2.1) requires $\sum _ {k=1}^\infty \big(\sum _ {j=k}^\infty \vert\theta _ j\vert^r\big)^{\frac{1}{1+r}} \lt \infty$ (for $r \ge 1$, Pham and Tran (1985, Theorem 2.1) obtain $\beta(\ell) \le K \sum _ {m=\ell}^\infty \big(\sum _ {j=m}^\infty \vert\theta _ j\vert\big)^{\frac{r}{1+r}}$ under $\theta(z) \ne 0$ on $\vert z\vert \le 1$). (2) *Extension (ARMA case) of `Theorem 14.26` from Pham and Tran (1985, Theorem 2.1)*: For a causal $\mathop{\mathrm{ARMA}}\nolimits(p, q)$ process $\alpha(\mathrm{L})Y _ t = \alpha _ 0 + \theta(\mathrm{L})e _ t$ whose autoregressive roots satisfy $\vert z\vert \gt 1$ (`Theorem 14.25`), write $Y _ t = \frac{\alpha _ 0}{\alpha(1)} + \theta(\mathrm{L})X _ t$ where $X _ t$ is the causal $\mathop{\mathrm{AR}}\nolimits(p)$ process $\alpha(\mathrm{L})X _ t = e _ t$, with companion Markov state $\widetilde{X} _ t = (X _ t, \dots, X _ {t-p+1})' = 𝑨\widetilde{X} _ {t-1} + e _ 1 e _ t$. Under $\Vert 𝑨^k\Vert \le C _ 0 \bar{\rho}^k$ ($\bar{\rho} \in (0, 1)$, `Theorem 14.24`), for any initial states $x, x' \in ℝ^p$ at time ${0}$, unrolling $p$ steps shows $\widetilde{X} _ p = 𝑨^p x + \sum _ {j=0}^{p-1} 𝑨^j e _ 1 e _ {p-j}$ where $𝑴 _ p := [e _ 1, 𝑨e _ 1, \dots, 𝑨^{p-1}e _ 1] \in ℝ^{p \times p}$ is lower-triangular with ${1}$'s on the diagonal ($\det 𝑴 _ p = 1$, invertible!). Hence given $\widetilde{X} _ 0 = x$, $\widetilde{X} _ p$ has joint density $g _ p(w \mid x) = \prod _ {j=1}^p f\big([𝑴 _ p^{-1}(w - 𝑨^p x)] _ j\big)$. By telescoping product differences and $\int _ {ℝ} \vert f(u - \delta) - f(u)\vert\thinspace du \le L\vert\delta\vert$ ($L = \int \vert f'\vert$), total variation satisfies $\Vert P^\ell(x, \cdot) - P^\ell(x', \cdot)\Vert _ {\mathrm{TV}} \le \min(2, C _ 1 \Vert 𝑨^{\ell-p}(x - x')\Vert) \le 2\min(1, C _ 2 \bar{\rho}^\ell (\Vert x\Vert + \Vert x'\Vert))$ for $\ell \ge p$. Integrating against the stationary law of $(\widetilde{X} _ 0, \widetilde{X} _ 0')$ using $\min(1, u) \le u^{\min(r, 1)}$ and $𝔼\Vert\widetilde{X} _ 0\Vert^r \le C _ 3 𝔼\vert e _ 0\vert^r \lt \infty$ (via $\bar{\rho}^{jr}$ for $0 \lt r \lt 1$ or Minkowski for $r \ge 1$) yields exponential $\beta$-mixing $\beta _ {\widetilde{X}}(\ell) \le C _ 4 (\bar{\rho}^{\min(r, 1)/2})^\ell$! Finally, since $Y _ t = \frac{\alpha _ 0}{\alpha(1)} + X _ t + \sum _ {j=1}^q \theta _ j X _ {t-j}$ is a finite $q$-lag measurable function of $X _ t$, `Theorem 14.12` yields $\alpha _ Y(\ell) \le \frac{1}{2}\beta _ X(\ell - q) \le C\lambda^\ell$ for $\lambda := \bar{\rho}^{\min(r, 1)/2} \in (0, 1)$ and all ${\ell \ge 1}$ (note that reducing through the companion $\mathop{\mathrm{AR}}\nolimits(p)$ state $X _ t$ and `Theorem 14.12` avoids needing any invertibility condition on $\theta(z)$ in this ARMA extension!).

**Note.** Section 14.28 Mixing Properties of Linear Processes. Source passage: Ch_14/Ch_14.md, lines 1235-1248; manuscript p. 477.

**Note (references).** (1) Chanda, K. C. (1974): “Strong mixing properties of linear stochastic processes,” *Journal of Applied Probability*, 11, 401-408. · [DOI 10.2307/3212764](https://doi.org/10.2307/3212764) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Gorodetskii, V. V. (1977): “On the strong mixing property for linear sequences,” *Theory of Probability and Its Applications*, 22, 411-413. · [DOI 10.1137/1122049](https://doi.org/10.1137/1122049) (4) Pham, Tuan D. and Lanh T. Tran (1985): “Some mixing properties of time series models,” *Stochastic Processes and their Applications*, 19, 297-303. · [DOI 10.1016/0304-4149(85)90031-6](https://doi.org/10.1016/0304-4149%2885%2990031-6)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/LinearFilterMixing.lean#L993-L1104)
