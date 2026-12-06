[Econometrics: records](../README.md) / [`ch24`](README.md)

### Theorem 24.4

**Depends on:** Definition (24.4 check function), Definition (24.6 quantile regression estimator), Definition (24.7 quantile regression error density), Theorem 24.3, Theorem 22.4, Theorem 22.6

**Regime.** inherited: Theorem 24.3; conditional density f_tau(e &#124; x) continuous in e; beta_tau in interior of parameter space

**Delivers.** convergence in distribution sqrt(n)(beta_hat_tau - beta_tau) ->\_d N(0, V_tau) with sandwich covariance V_tau = Q_tau^{-1} Omega_tau Q_tau^{-1}

**Statement.**
**Theorem 24.4 Asymptotic Distribution of Quantile Regression Estimator**
In addition to the assumptions of Theorem 24.3, assume that $f _ {\tau}(e \mid x)$ is continuous in $e$, and $\beta _ {\tau}$ is in the interior of the parameter space. Then as $n \rightarrow \infty$

$$
    \sqrt{n}\left(\widehat{\beta} _ {\tau}-\beta _ {\tau}\right) \xrightarrow[d]{ } \mathrm{N}\left(0, 𝑽 _ {\tau}\right)
$$

where $𝑽 _ {\tau}=𝑸 _ {\tau}^{-1} \Omega _ {\tau} 𝑸 _ {\tau}^{-1}$ and $\Omega _ {\tau}=𝔼\left[X X^{\prime} \psi _ {\tau}^{2}\right]$ for $\psi _ {\tau}=\tau-\mathbb{1}\left\lbrace Y\lt X^{\prime} \beta _ {\tau}\right\rbrace$.

**Referenced equations:**

$$
    𝑸 _ {\tau} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} f _ {\tau}(0 \mid X)\right]\gt0 \qquad (24.18)
$$

$$
    \frac{\partial^{2}}{\partial \beta \partial \beta^{\prime}} M(\beta ; \tau)=\frac{\partial}{\partial \beta^{\prime}} 𝔼\left[X F _ {\tau}\left(X^{\prime}\left(\beta-\beta _ {\tau}\right) \mid X\right)\right]=𝔼\left[X X^{\prime} f _ {\tau}\left(X^{\prime}\left(\beta-\beta _ {\tau}\right) \mid X\right)\right] . \qquad (24.22)
$$

**Proof.**
Since $\widehat{\beta} _ {\tau}$ is an m-estimator with a discontinuous score we verify the conditions of Theorem 22.6, which holds under conditions 1, 2, 3, and 5 of Theorem 22.4, $\left\Vert X \psi _ {\tau}\left(Y-X^{\prime} \beta\right)\right\Vert \leq G(Y, X)$ with $𝔼\left[G(Y, X)^{2}\right]\lt\infty$, plus one of the four listed categories.

It is useful to observe that because $\psi _ {\tau}(u) \leq 1$,

$$
    \left\Vert X \psi _ {\tau}\left(Y-X^{\prime} \beta\right)\right\Vert \leq\Vert X\Vert . \qquad (24.23)
$$

We verify conditions 1, 2, 3, and 5 of Theorem 22.4. Condition 1 holds because (24.23) implies $𝔼\left[\Vert X\Vert^{2} \psi _ {\tau}^{2}\right] \leq 𝔼\Vert X\Vert^{2}\lt\infty$. Condition 2 holds by (24.18). Equation (24.22) shows that $\frac{\partial^{2}}{\partial \beta \partial \beta^{\prime}} M(\beta ; \tau)$ is continuous under the assumption that $f _ {\tau}(e \mid x)$ is continuous in $e$, implying condition 3. Condition 5 holds by assumption.

The upper bound (24.23) satisfies $𝔼\Vert X\Vert^{2}\lt\infty$, as needed. It remains to verify one of the four listed categories of Theorem 22.6. Observe that $\psi _ {\tau}(u)$ is a function of bounded variation, so $\psi _ {\tau}\left(Y-X^{\prime} \beta\right)$ is in the second category. The score $X \psi _ {\tau}\left(Y-X^{\prime} \beta\right)$ is the product of the Lipschitz-continuous function $X$ and $\psi _ {\tau}\left(Y-X^{\prime} \beta\right)$, and thus falls in the third category. This shows that Theorem 22.6 can be applied.

We have verified the conditions for Theorem 22.6 so asymptotic normality follows. For the covariance matrix we calculate that

$$
    𝔼\left[\left(X \psi _ {\tau}\right)\left(X \psi _ {\tau}\right)^{\prime}\right]=𝔼\left[X X^{\prime} \psi _ {\tau}^{2}\right]=\Omega _ {\tau} .
$$

**Note (printed slip).** Before (24.23), the proof prints "because $\psi _ {\tau}(u) \leq 1$"; read "because $\vert\psi _ {\tau}(u)\vert \leq 1$", since $\psi _ {\tau}(u)=\tau-1\lt0$ for $u\lt0$.

**Note (addendum).** Mathematical completion: Completing every step of the `Theorem 22.6` proof requires four explicit verifications: (1) *Continuity of* $𝑸(\beta)$: Under $0 \le f _ {\tau}(u \mid x) \le D$, $u \mapsto f _ {\tau}(u \mid x)$ continuous on $ℝ$, and $𝔼\Vert X\Vert^{2} \lt \infty$, as $\beta _ {m} \to \beta$ we have $XX^{\prime}f _ {\tau}(X^{\prime}(\beta _ {m} - \beta _ {\tau}) \mid X) \to XX^{\prime}f _ {\tau}(X^{\prime}(\beta - \beta _ {\tau}) \mid X)$ a.s. with integrable envelope $D\Vert X\Vert^{2} \in L^{1}$, so DCT (`hansen_2022_probabilitystatistics :: Theorem A.26`) proves entrywise continuity of (24.22). (2) *Function-class entropy and* $L^{2}(P)$*-continuity*: In `Theorem 22.6` Part 3, $\lbrace\psi _ {\tau}(Y - X^{\prime}\beta) : \beta \in 𝒩\rbrace$ is uniformly bounded ($\vert\psi _ {\tau}\vert \le 1$) and built from half-space indicators $\lbrace\mathbb{1}\lbrace Y - X^{\prime}\beta \lt 0\rbrace\rbrace$ of VC-index $\le k + 2$ (`hansen_2022_probabilitystatistics :: Theorem 18.7`), so multiplying by the fixed vector $X \in L^{2}(P)$ preserves polynomial uniform $L^{2}(Q)$-covering numbers under envelope $G(Y, X) = \Vert X\Vert$ (Andrews (1994, Theorem 3); van der Vaart and Wellner (1996, Lemma 2.6.18)). Crucially, `Theorem 22.6` (`hansen_2022_probabilitystatistics :: Theorem 18.6`) also requires mean-square score continuity at $\beta _ {\tau}$: using $\vert\psi _ {\tau}(Y - X^{\prime}\beta) - \psi _ {\tau}(e)\vert \le \mathbb{1}\lbrace\vert e\vert \le \Vert X\Vert\Vert\beta - \beta _ {\tau}\Vert\rbrace$ and $f _ {\tau}(\cdot \mid X) \le D$, $𝔼[\Vert X\Vert^{2}\vert\psi _ {\tau}(Y - X^{\prime}\beta) - \psi _ {\tau}(e)\vert^{2}] \le 𝔼[\Vert X\Vert^{2}\min(1, 2D\Vert X\Vert\Vert\beta - \beta _ {\tau}\Vert)] \to 0$ as $\beta \to \beta _ {\tau}$ by DCT since $\Vert X\Vert^{2} \in L^{1}$. (3) *Approximate sample FOC* $\sqrt{n}\bar{\psi} _ {n}(\widehat{\beta} _ {\tau}) = o _ {p}(1)$: Because $\bar{\psi} _ {n}(\widehat{\beta} _ {\tau}) = -n^{-1}\sum _ {i=1}^{n}X _ {i}\psi _ {\tau}(\widehat{e} _ {i}(\tau))$ is not identically ${0}$, on $\lbrace\widehat{\beta} _ {\tau} \in \mathop{\mathrm{int}}\nolimits(B)\rbrace$ (probability ${\to 1}$) the subgradient bound from `Definition (24.6 quantile regression estimator)` gives $\sqrt{n}\Vert\bar{\psi} _ {n}(\widehat{\beta} _ {\tau})\Vert \le n^{-1/2}\sum _ {i : Y _ {i} = X _ {i}^{\prime}\widehat{\beta} _ {\tau}}\Vert X _ {i}\Vert$. Atomlessness of $Y _ {i} \mid X _ {i}$ implies no $k + 1$ observations lie on any hyperplane $y = x^{\prime}\beta$ simultaneously a.s. (${\char"23}\lbrace i : Y _ {i} = X _ {i}^{\prime}\widehat{\beta} _ {\tau}\rbrace \le k$ a.s.), and $𝔼\Vert X _ {1}\Vert^{2} \lt \infty$ implies $ℙ[\max _ {1 \le i \le n}\Vert X _ {i}\Vert \gt \varepsilon\sqrt{n}] \le \varepsilon^{-2}𝔼[\Vert X _ {1}\Vert^{2}\mathbb{1}\lbrace\Vert X _ {1}\Vert \gt \varepsilon\sqrt{n}\rbrace] \to 0$, yielding $\sqrt{n}\Vert\bar{\psi} _ {n}(\widehat{\beta} _ {\tau})\Vert \le k\max _ {1 \le i \le n}\Vert X _ {i}\Vert/\sqrt{n} \xrightarrow{p} 0$ (alternatively, Koenker and Bassett (1978), Pollard (1991), van der Vaart (1998, Theorem 5.23), and Newey and McFadden (1994, Theorem 7.1) expand the localized convex objective $\sum _ {i=1}^{n}[\rho _ {\tau}(e _ {i} - n^{-1/2}X _ {i}^{\prime}u) - \rho _ {\tau}(e _ {i})]$ directly without invoking sample FOCs or uniform density bounds away from ${0}$; this route uses $u \mapsto f _ {\tau}(u \mid x)$ only through continuity at $u = 0$, so the statement's continuity of $f _ {\tau}(\cdot \mid x)$ on $ℝ$ can be weakened to continuity at ${0}$ for $P _ {X}$-a.e. $x$, as in `Theorem 24.3`). (4) *Necessity of* $𝑸 _ {\tau} \gt 0$: If $X \equiv 1$ and $f _ {0.5}(u) = \frac{3}{2}u^{2}\mathbb{1} _ {[-1,1]}(u)$ so $f _ {0.5}(0) = 0$ ($𝑸 _ {0.5} = 0$), $\widehat{\beta} _ {0.5}$ converges at rate $n^{1/6}$ to a non-Gaussian limit rather than $n^{1/2}$.

**Note.** Section 24.7 Asymptotic Distribution. Source passage: Ch_24/Ch_24.md, lines 345-352; proof lines 702-720; manuscript p. 798.

**Note (references).** (1) Andrews, Donald W.K. (1994): “Empirical process methods in econometrics”, in *Handbook of Econometrics*, *Volume 4*, ch 37. Robert F. Engle and Daniel L. McFadden (editors), 2247-2294. Elsevier. · [DOI 10.1016/S1573-4412(05)80006-6](https://doi.org/10.1016/S1573-4412%2805%2980006-6) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Koenker, Roger and Gilbert Bassett (1978): “Regression quantiles,” *Econometrica*, 46, 33-50. · [DOI 10.2307/1913643](https://doi.org/10.2307/1913643) (4) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (5) Pollard, David (1991): “Asymptotics for least absolute deviation regression estimators,” *Econometric Theory*, 7, 186-199. · [DOI 10.1017/s0266466600004394](https://doi.org/10.1017/s0266466600004394) (6) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256) (7) van der Vaart, Aad W. and Jon A. Wellner (1996): *Weak Convergence and Empirical Processes*, Springer. · [DOI 10.1007/978-1-4757-2545-2](https://doi.org/10.1007/978-1-4757-2545-2)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch24/QuantileAsymptotics.lean#L1193-L1340). Also: [`theorem_24_4`](../../../lean/Hansen_METRICS/Ch24/QuantileAsymptotics.lean#L1043-L1191)
