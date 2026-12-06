[Econometrics: records](../README.md) / [`ch24`](../ch24.md) / part 2 of 3

### Definition (24.4 best linear quantile predictor)

**Depends on:** Definition (24.4 linear quantile regression model), Definition (24.4 check function)

**Statement.**
As for mean and median regression we should think of the linear model $X^{\prime} \beta$ as an approximation. In general we therefore define the coefficient $\beta$ as the **best linear quantile predictor**

$$
    \beta _ {\tau} \stackrel{\text { def }}{=} \underset{b}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\left[\rho _ {\tau}\left(Y-X^{\prime} b\right)\right] . \qquad (24.16)
$$

This equals the true conditional quantile coefficient when true function is linear. The first order condition for minimization implies that

$$
    𝔼\left[X \psi _ {\tau}(e)\right]=0 .
$$

**Note (addendum).** Mathematical completion: For $\tau \in (0, 1)$, $M(b; \tau) := 𝔼[\rho _ {\tau}(Y - X^{\prime}b)]$ is finite for all $b \in ℝ^{k}$ under $𝔼\vert Y\vert \lt \infty$ and $𝔼\Vert X\Vert \lt \infty$, and attains its global minimum on $ℝ^{k}$ whenever $X$ is non-collinear ($\inf _ {\Vert u\Vert=1}𝔼\vert X^{\prime}u\vert =: c _ {0} \gt 0$), since $\rho _ {\tau}(v) \ge \min(\tau, 1 - \tau)\vert v\vert$ implies $M(b; \tau) \ge \min(\tau, 1 - \tau)c _ {0}\Vert b\Vert - 𝔼\vert Y\vert \to +\infty$ as $\Vert b\Vert \to \infty$ (uniqueness holds when $𝑸 _ {\tau} \gt 0$ as in `Theorem 24.3`). The exact first-order condition $𝔼[X\psi _ {\tau}(e)] = 0$ additionally requires $ℙ[Y = X^{\prime}\beta _ {\tau}] = 0$ (no mass on the kink hyperplane $e = 0$); if $ℙ[e = 0] \gt 0$, only $0 \in \lbrace-𝔼[X(\tau - \mathbb{1}\lbrace e \lt 0\rbrace - W\mathbb{1}\lbrace e = 0\rbrace)] : W \in [0, 1] \text{ measurable}\rbrace$ holds (for $X \equiv 1$ and $Y \equiv 0$, $\beta _ {\tau} = 0$ and $e \equiv 0$, yet $𝔼[X\psi _ {\tau}(e)] = \tau \ne 0$). Under smooth conditional densities, Angrist, Chernozhukov, and Fernández-Val (2006, Theorem 1) show $\beta _ {\tau}$ minimizes a conditional-density-weighted $L^{2}$ specification error $𝔼[w _ {\tau}(X, \beta _ {\tau})(q _ {\tau}(X) - X^{\prime}\beta _ {\tau})^{2}]$.

**Note.** Here $e = Y - X'\beta _ {\tau}$ denotes the error relative to the best linear quantile predictor. Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 248-258; manuscript p. 796.

**Note (references).** (1) Angrist, Joshua, Victor Chernozhukov, and Iván Fernández-Val (2006): “Quantile regression under misspecification, with an application to the U.S. wage structure,” *Econometrica*, 74, 539-563. · [DOI 10.1111/j.1468-0262.2006.00671.x](https://doi.org/10.1111/j.1468-0262.2006.00671.x)

---

### Definition (24.6 quantile regression estimator)

**Depends on:** Definition (24.4 check function), Definition (24.4 best linear quantile predictor)

**Statement.**
Theorem 24.2 shows that in the linear quantile regression model the coefficient $\beta _ {\tau}$ minimizes $M(\beta ; \tau)=$ $𝔼\left[\rho _ {\tau}\left(Y-X^{\prime} \beta\right)\right]$, the expected check function loss. The estimator of this function is the sample average

$$
    M _ {n}(\beta ; \tau)=\frac{1}{n} \sum _ {i=1}^{n} \rho _ {\tau}\left(Y _ {i}-X _ {i}^{\prime} \beta\right) .
$$

Since $\beta _ {\tau}$ minimizes $M(\beta ; \tau)$ which is estimated by $M _ {n}(\beta ; \tau)$ the m-estimator for $\beta _ {\tau}$ is the minimizer of $M _ {n}(\beta ; \tau)$ :

$$
    \widehat{\beta} _ {\tau}=\underset{\beta}{\mathop{\mathrm{argmin}}\nolimits} M _ {n}(\beta ; \tau) .
$$

This is called the **Quantile Regression** estimator of $\beta _ {\tau}$.

The quantile regression residuals $\widehat{e} _ {i}(\tau)=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {\tau}$ satisfy the approximate property

$$
    \frac{1}{n} \sum _ {i=1}^{n} X _ {i} \psi _ {\tau}\left(\widehat{e} _ {i}(\tau)\right) \simeq 0 . \qquad (24.17)
$$

**Note (addendum).** Mathematical completion: Introducing slack vectors $u _ {i} = \max(Y _ {i} - X _ {i}^{\prime}\beta, 0) \ge 0$ and $v _ {i} = \max(X _ {i}^{\prime}\beta - Y _ {i}, 0) \ge 0$ casts $\min _ {\beta \in ℝ^{k}} M _ {n}(\beta; \tau)$ for $\tau \in (0, 1)$ as the bounded-below linear program $\min _ {\beta \in ℝ^{k},\thinspace u, v \in ℝ _ {+}^{n}} n^{-1}[\tau 𝟏 _ {n}^{\prime}u + (1 - \tau)𝟏 _ {n}^{\prime}v]$ subject to $𝑿\beta + u - v = 𝒀$ (dual: $\max _ {d \in [\tau - 1, \tau]^{n} : 𝑿^{\prime}d = 0} n^{-1}𝒀^{\prime}d$), so $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in ℝ^{k}} M _ {n}(\beta; \tau)$ is always nonempty (and compact iff $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$; on compact $B \subset ℝ^{k}$, the Measurable Maximum Theorem yields a Borel-measurable selector $\widehat{\beta} _ {\tau}$). By convex subdifferential optimality (Koenker and Bassett (1978, Theorem 3.1); Koenker (2005, Theorem 2.1)), $\widehat{\beta} _ {\tau}$ minimizes $M _ {n}(\cdot; \tau)$ over $ℝ^{k}$ iff there exist $w _ {i} \in [\tau - 1, \tau]$ for $i \in 𝒵 := \lbrace i : \widehat{e} _ {i}(\tau) = 0\rbrace$ such that $\sum _ {i \notin 𝒵} X _ {i}\psi _ {\tau}(\widehat{e} _ {i}(\tau)) + \sum _ {i \in 𝒵} X _ {i}w _ {i} = 0$. Contrary to the subsequent prose remark that $\widehat{e} _ {i}(\tau) \ne 0$ for all $i$ occurs with high probability when $Y$ is continuous, whenever $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ every basic (vertex) solution interpolates at least $k$ observations ($\vert 𝒵\vert \ge k$, with $\vert 𝒵\vert = k$ a.s. when $Y _ {i} \mid X _ {i}$ is continuous), and if $X _ {i}$ contains an intercept and $n\tau \notin ℤ$, $\widehat{e} _ {i}(\tau) \ne 0$ for all $i$ has probability *zero* since $\sum _ {i=1}^{n}(\tau - \mathbb{1}\lbrace\widehat{e} _ {i}(\tau) \lt 0\rbrace) = 0$ has no integer solution; instead, setting $\psi _ {\tau}(0) = \tau$ gives the exact bound $\bigl\Vert n^{-1}\sum _ {i=1}^{n}X _ {i}\psi _ {\tau}(\widehat{e} _ {i}(\tau))\bigr\Vert = \bigl\Vert n^{-1}\sum _ {i \in 𝒵}X _ {i}(\tau - w _ {i})\bigr\Vert \le n^{-1}\sum _ {i \in 𝒵}\Vert X _ {i}\Vert$.

**Note.** Section 24.6 Estimation. Source passage: Ch_24/Ch_24.md, lines 290-302, 305-309; manuscript p. 797.

**Note (references).** (1) Koenker, Roger (2005): *Quantile Regression*, Cambridge University Press. · [DOI 10.1017/cbo9780511754098](https://doi.org/10.1017/cbo9780511754098) (2) Koenker, Roger and Gilbert Bassett (1978): “Regression quantiles,” *Econometrica*, 46, 33-50. · [DOI 10.2307/1913643](https://doi.org/10.2307/1913643)

---

### Definition (24.7 quantile regression error density)

**Depends on:** Definition (24.4 best linear quantile predictor)

**Statement.**
Let $\beta _ {\tau}$ be defined in (24.16), $e=Y-X^{\prime} \beta _ {\tau}$, and $f _ {\tau}(e \mid x)$ denote the conditional density of $e$ given $X=x$.

**Referenced equations:**

$$
    \beta _ {\tau} \stackrel{\text { def }}{=} \underset{b}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\left[\rho _ {\tau}\left(Y-X^{\prime} b\right)\right] . \qquad (24.16)
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $\beta _ {\tau} \in ℝ^{k}$ solving (24.16) to exist and the regular conditional distribution of $e = Y - X^{\prime}\beta _ {\tau}$ given $X = x$ to be absolutely continuous with respect to Lebesgue measure on $ℝ$ for $P _ {X}$-a.e. $x$, with a jointly Borel-measurable density $(u, x) \mapsto f _ {\tau}(u \mid x)$. Crucially, because a Radon–Nikodym density in $u$ is determined only up to Lebesgue-null sets while ${\lbrace0\rbrace}$ has Lebesgue measure zero, evaluating $f _ {\tau}(0 \mid X)$ in (24.18) requires $u \mapsto f _ {\tau}(u \mid x)$ to be continuous at $u = 0$ (or $u \mapsto F _ {\tau}(u \mid x)$ to be differentiable at $u = 0$ with derivative $f _ {\tau}(0 \mid x){}$) for $P _ {X}$-a.e. $x$ so $f _ {\tau}(0 \mid X)$ is uniquely pinned down.

**Note.** Section 24.7 Asymptotic Distribution. Source passage: Ch_24/Ch_24.md, lines 318-318; manuscript p. 798.

---

### Theorem 24.3

**Depends on:** Definition (24.4 check function), Definition (24.4 best linear quantile predictor), Definition (24.6 quantile regression estimator), Definition (24.7 quantile regression error density), Theorem 22.3

**Regime.** i.i.d. (Y_i, X_i); E&#124;Y&#124; < infty; E[&#124;&#124;X&#124;&#124;^2] < infty; conditional error density f_tau(e &#124; x) <= D < infty; compact parameter space for beta; tau in (0, 1) with Q_tau = E[X X' f_tau(0 &#124; X)] > 0

**Delivers.** consistency in probability of the quantile regression estimator beta_hat_tau for the best linear quantile predictor beta_tau

**Statement.**
**Theorem 24.3 Consistency of Quantile Regression Estimator**
Assume that $\left(Y _ {i}, X _ {i}\right)$ are i.i.d., $𝔼\vert Y\vert\lt\infty, 𝔼\left[\Vert X\Vert^{2}\right]\lt\infty, f _ {\tau}(e \mid x)$ exists and satisfies $f _ {\tau}(e \mid x) \leq D\lt\infty$, and the parameter space for $\beta$ is compact. For any $\tau \in(0,1)$ such that

$$
    𝑸 _ {\tau} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} f _ {\tau}(0 \mid X)\right]\gt0 \qquad (24.18)
$$

then $\widehat{\beta} _ {\tau} \underset{p}{\longrightarrow} \beta _ {\tau}$ as $n \rightarrow \infty$.

**Referenced equations:**

$$
    \beta _ {\tau} \stackrel{\text { def }}{=} \underset{b}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\left[\rho _ {\tau}\left(Y-X^{\prime} b\right)\right] . \qquad (24.16)
$$

**Proof.**
The quantile regression estimator is an m-estimator, so we appeal to Theorem 22.3, which holds under five conditions. Conditions 1 and 4 are satisfied by assumption, and condition 2 holds because $\rho _ {\tau}\left(Y-X^{\prime} \beta\right)$ is continuous in $\beta$ as $\rho _ {\tau}(u)$ is a continuous function. For condition 3, observe that $\left\vert\rho _ {\tau}\left(Y-X^{\prime} \beta\right)\right\vert \leq\vert Y\vert+\bar{\beta}\Vert X\Vert$ where $\bar{\beta}=\sup _ {\beta \in B}\Vert\beta\Vert$. The right side has finite expectation under the assumptions.

For condition 5 we need to show that $\beta _ {\tau}$ uniquely minimizes $M(\beta ; \tau)$. It is a minimizer by (24.16). It is unique because $M(\beta ; \tau)$ is a convex function and

$$
    \frac{\partial^{2}}{\partial \beta \partial \beta^{\prime}} M\left(\beta _ {\tau} ; \tau\right)=𝔼\left[X X^{\prime} f _ {\tau}(0 \mid X)\right]\gt0 . \qquad (24.20)
$$

The inequality holds by assumption; we now establish the equality.

Exchanging integration and differentiation, using $\psi _ {\tau}(x)=\frac{d}{d x} \rho _ {\tau}(x)=\tau-\mathbb{1}\lbrace x\lt0\rbrace$, the law of iterated expectations, and the conditional distribution function $F _ {\tau}(u \mid x)=𝔼[\mathbb{1}\lbrace e\lt u\rbrace \mid X]$

$$
    \begin{aligned}
    \frac{\partial}{\partial \beta} M(\beta ; \tau) & =-𝔼\left[X \psi _ {\tau}\left(Y-X^{\prime} \beta\right)\right] \cr
    & =-\tau 𝔼[X]+𝔼\left[X 𝔼\left[\mathbb{1}\left\lbrace Y\lt X^{\prime}\left(\beta-\beta _ {\tau}\right)\right\rbrace \mid X\right]\right] \cr
    & =-\tau 𝔼[X]+𝔼\left[X F _ {\tau}\left(X^{\prime}\left(\beta-\beta _ {\tau}\right) \mid X\right)\right] . \qquad (24.21)
    \end{aligned}
$$

Hence

$$
    \frac{\partial^{2}}{\partial \beta \partial \beta^{\prime}} M(\beta ; \tau)=\frac{\partial}{\partial \beta^{\prime}} 𝔼\left[X F _ {\tau}\left(X^{\prime}\left(\beta-\beta _ {\tau}\right) \mid X\right)\right]=𝔼\left[X X^{\prime} f _ {\tau}\left(X^{\prime}\left(\beta-\beta _ {\tau}\right) \mid X\right)\right] . \qquad (24.22)
$$

The right-hand-side of (24.22) is bounded below $𝔼\left[X X^{\prime}\right] D$ which has finite elements under the assumptions. (24.22) is also positive semi-definite for all $\beta$ so $M(\beta ; \tau)$ is globally convex. Evaluated at $\beta _ {\tau}$, (24.22) equals (24.20). This shows that $M(\beta ; \tau)$ is strictly convex at the minimum $\beta _ {\tau}$. Thus the latter is the unique minimizer.

Together we have established the five conditions of Theorem 22.3 as needed.

**Note (printed slip).** In the second line of the display leading to (24.21), the proof prints $\text{"}\mathbb{1}\lbrace Y\lt X^{\prime}(\beta-\beta _ {\tau})\rbrace$"; read $\text{"}\mathbb{1}\lbrace e\lt X^{\prime}(\beta-\beta _ {\tau})\rbrace$", since $Y-X^{\prime}\beta = e-X^{\prime}(\beta-\beta _ {\tau})$.

**Note (addendum).** Mathematical completion: Four mathematical points make the statement and proof completely rigorous: (1) *Parameter space and continuity of* $f _ {\tau}(\cdot \mid x)$ *at* ${0}$: Implicitly assume $\beta _ {\tau} \in B$ (with $\beta _ {\tau}$ minimizing $M(\cdot; \tau)$ unconstrained on $ℝ^{k}$ or $\beta _ {\tau} \in \mathop{\mathrm{int}}\nolimits(B)$ so $\nabla M(\beta _ {\tau}; \tau) = 0$) and that $u \mapsto f _ {\tau}(u \mid x)$ is continuous at $u = 0$ for $P _ {X}$-a.e. $x$: without continuity at ${0}$, modifying the density of $e \sim \frac{1}{2}\mathrm{Uniform}[-2,-1] + \frac{1}{2}\mathrm{Uniform}[1,2]$ ($X \equiv 1$) on the Lebesgue-null singleton ${\lbrace0\rbrace}$ to $f _ {0.5}(0 \mid 1) := 1 \le 1$ satisfies $𝑸 _ {0.5} = 1 \gt 0$, yet $\mathop{\mathrm{argmin}}\nolimits _ {b \in [-2,2]} M(b; 0.5) = [-1, 1]$ is non-unique and $\widehat{\beta} _ {0.5}$ fails to converge in probability. (2) *Leibniz/DCT interchanges in (24.21)–(24.22)*: Since $0 \le f _ {\tau}(\cdot \mid X) \le D$ implies $ℙ[Y - X^{\prime}\beta = 0] = 0$ for every $\beta \in ℝ^{k}$ and $\vert\rho _ {\tau}(Y - X^{\prime}b _ {1}) - \rho _ {\tau}(Y - X^{\prime}b _ {2})\vert \le \Vert X\Vert\Vert b _ {1} - b _ {2}\Vert$ with $𝔼\Vert X\Vert \le (𝔼\Vert X\Vert^{2})^{1/2} \lt \infty$, `hansen_2022_probabilitystatistics :: Theorem A.26` (DCT) justifies (24.21). At $\beta = \beta _ {\tau}$, for any $d \in ℝ^{k}$ and $t \ne 0$, $\bigl\Vert t^{-1}X\bigl(F _ {\tau}(tX^{\prime}d \mid X) - F _ {\tau}(0 \mid X)\bigr)\bigr\Vert = \Vert X\Vert\bigl\vert t^{-1}\int _ {0}^{tX^{\prime}d}f _ {\tau}(s \mid X)\thinspace ds\bigr\vert \le D\Vert X\Vert^{2}\Vert d\Vert \in L^{1}$, and continuity of $f _ {\tau}(\cdot \mid X)$ at ${0}$ gives $t^{-1}\int _ {0}^{tX^{\prime}d}f _ {\tau}(s \mid X)\thinspace ds \to (X^{\prime}d)f _ {\tau}(0 \mid X)$ a.s. as $t \to 0$, so DCT yields $\nabla^{2}M(\beta _ {\tau}; \tau) = 𝔼[XX^{\prime}f _ {\tau}(0 \mid X)] = 𝑸 _ {\tau}$. (3) *Global uniqueness*: Expectation preserves convexity of $\beta \mapsto \rho _ {\tau}(Y - X^{\prime}\beta)$ without needing (24.22) away from $\beta _ {\tau}$; since $\nabla M(\beta _ {\tau}; \tau) = 0$ and $𝑸 _ {\tau} \gt 0$, Peano's Taylor expansion gives $M(\beta _ {\tau} + h; \tau) - M(\beta _ {\tau}; \tau) = \frac{1}{2}h^{\prime}𝑸 _ {\tau}h + o(\Vert h\Vert^{2}) \ge \frac{1}{4}\lambda _ {\min}(𝑸 _ {\tau})\Vert h\Vert^{2} \gt 0$ for $0 \lt \Vert h\Vert \le r _ {0}$, and convexity extends strict positivity to $\Vert h\Vert \gt r _ {0}$ via $M(\beta _ {\tau} + h; \tau) - M(\beta _ {\tau}; \tau) \ge (\Vert h\Vert/r _ {0})[M(\beta _ {\tau} + r _ {0}h/\Vert h\Vert; \tau) - M(\beta _ {\tau}; \tau)] \gt 0$. (4) *Avoiding compactness (and* $𝔼\vert Y\vert \lt \infty$*) via convexity*: On unconstrained $\Theta = ℝ^{k}$, $M _ {n}(\beta; \tau) - M _ {n}(\beta _ {\tau}; \tau)$ is convex with $\vert\rho _ {\tau}(Y _ {i} - X _ {i}^{\prime}\beta) - \rho _ {\tau}(Y _ {i} - X _ {i}^{\prime}\beta _ {\tau})\vert \le \Vert X _ {i}\Vert\Vert\beta - \beta _ {\tau}\Vert$ (needing only $𝔼\Vert X\Vert \lt \infty$), so pointwise WLLN convergence (`Theorem 6.1`) and the Convexity Lemma (Pollard (1991); Rockafellar (1970, Theorem 10.8); Newey and McFadden (1994, Theorem 2.7)) yield $\widehat{\beta} _ {\tau} \xrightarrow{p} \beta _ {\tau}$ without compactness of $B$.

**Note.** Section 24.7 Asymptotic Distribution. Source passage: Ch_24/Ch_24.md, lines 320-327; proof lines 672-700; manuscript p. 798.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (3) Pollard, David (1991): “Asymptotics for least absolute deviation regression estimators,” *Econometric Theory*, 7, 186-199. · [DOI 10.1017/s0266466600004394](https://doi.org/10.1017/s0266466600004394) (4) Rockafellar, R. Tyrrell (1970): *Convex Analysis*, Princeton University Press. · [DOI 10.1515/9781400873173](https://doi.org/10.1515/9781400873173)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch24/QuantileAsymptotics.lean#L829-L866)

---

### Definition (24.7 quantile independence)

**Depends on:** Definition (24.7 quantile regression error density)

**Statement.**
A technical condition is (24.18) which is used to establish uniqueness of the coefficient $\beta _ {\tau}$. One sufficient condition for (24.18) occurs when the conditional density $f _ {\tau}(e \mid x)$ doesn't depend on $x$ at $e=0$, thus $f _ {\tau}(0 \mid x)=f _ {\tau}(e)$ and

$$
    𝑸 _ {\tau}=𝔼\left[X X^{\prime}\right] f _ {\tau}(0) . \qquad (24.19)
$$

In this context, (24.18) holds if $𝔼\left[X X^{\prime}\right]\gt0$ and $f _ {\tau}(0)\gt0$. The assumption that $f _ {\tau}(e \mid x)$ doesn't depend on $x$ at $e=0$ (we call this **quantile independence**) is a traditional assumption in the early median regression/quantile regression literature, but does not make sense outside the narrow context where $e$ is independent of $X$. Thus we should avoid (24.19) whenever possible, and if not view it as a convenient simplification rather than a literal truth. The assumption that $f _ {\tau}(0)\gt0$ means that there are a non-trivial set of observations for which the error $e$ is near zero, or equivalently for which $Y$ is close to $X^{\prime} \beta _ {\tau}$. These are the observations which provide the decisive information to pin down $\beta _ {\tau}$.

**Referenced equations:**

$$
    𝑸 _ {\tau} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} f _ {\tau}(0 \mid X)\right]\gt0 \qquad (24.18)
$$

**Note (printed slip).** The sentence preceding (24.19) prints $\text{"}f _ {\tau}(0 \mid x)=f _ {\tau}(e)$"; read $\text{"}f _ {\tau}(0 \mid x)=f _ {\tau}(0)$".

**Note (addendum).** Mathematical completion: Under bounded continuous conditional density $f _ {\tau}(u \mid x)$ with $f _ {\tau}(0 \mid x) = c _ {0}$ for $P _ {X}$-a.e. $x$, Tonelli's theorem gives the marginal error density $f _ {\tau}(u) = 𝔼[f _ {\tau}(u \mid X)]$, so $f _ {\tau}(0) = 𝔼[f _ {\tau}(0 \mid X)] = c _ {0} = f _ {\tau}(0 \mid X)$ $P _ {X}$-a.s., and under $𝔼\Vert X\Vert^{2} \lt \infty$ linearity of expectation yields (24.19). For the weaker bounded-truncation sufficient condition in the following paragraph, assume explicitly $ℙ[X \in 𝒳] \gt 0$ alongside $𝔼[XX^{\prime} \mid X \in 𝒳] \gt 0$ and $f _ {\tau}(0 \mid x) \ge c \gt 0$ on $𝒳$: since $f _ {\tau}(0 \mid X) \ge 0$ a.s., for every $a \in ℝ^{k} \setminus \lbrace0\rbrace$ we have $a^{\prime}𝑸 _ {\tau}a \ge 𝔼[(a^{\prime}X)^{2}f _ {\tau}(0 \mid X)\mathbb{1}\lbrace X \in 𝒳\rbrace] \ge c\thinspace ℙ[X \in 𝒳]\thinspace a^{\prime}𝔼[XX^{\prime} \mid X \in 𝒳]a \gt 0$, proving $𝑸 _ {\tau} \gt 0$.

**Note.** Section 24.7 Asymptotic Distribution. Source passage: Ch_24/Ch_24.md, lines 333-339; manuscript p. 798.

---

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

---

### Result (24.7 simplified asymptotic covariance matrices)

**Depends on:** Definition (24.4 linear quantile regression model), Definition (24.7 quantile independence), Theorem 24.3, Theorem 24.4

**Regime.** inherited: Theorem 24.4; correct conditional quantile specification Q_tau[Y &#124; X] = X'beta_tau for V_tau^c, plus quantile independence f_tau(0 &#124; x) = f_tau(0) > 0 for V_tau^0

**Delivers.** simplified asymptotic covariance formulas V_tau^c = tau(1-tau) Q_tau^{-1} Q Q_tau^{-1} and V_tau^0 = (tau(1-tau)/f_tau(0)^2) Q^{-1}

**Statement.**
Combined with (24.19) we have three levels of asymptotic covariance matrices.

1. General: $𝑽 _ {\tau}=𝑸 _ {\tau}^{-1} \Omega _ {\tau} 𝑸 _ {\tau}^{-1}$
2. Correct Specification: $𝑽 _ {\tau}^{c}=\tau(1-\tau) 𝑸 _ {\tau}^{-1} 𝑸 𝑸 _ {\tau}^{-1}$
3. Quantile Independence: $𝑽 _ {\tau}^{0}=\frac{\tau(1-\tau)}{f _ {\tau}(0)^{2}} 𝑸^{-1}$

**Referenced equations:**

$$
    𝑸 _ {\tau} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} f _ {\tau}(0 \mid X)\right]\gt0 \qquad (24.18)
$$

$$
    𝑸 _ {\tau}=𝔼\left[X X^{\prime}\right] f _ {\tau}(0) . \qquad (24.19)
$$

**Proof.**
The asymptotic covariance matrix in Theorem 24.4 simplifies under correct specification. If $ℚ _ {\tau}[Y \mid X]=$ $X^{\prime} \beta _ {\tau}$ then $𝔼\left[\psi _ {\tau}^{2} \mid X\right]=\tau(1-\tau)$. It follows that $\Omega _ {\tau}=\tau(1-\tau) 𝑸$ where $𝑸=𝔼\left[X X^{\prime}\right]$.

**Note (addendum).** Mathematical completion (complete derivations of $𝑽 _ {\tau}^{c}$ and $𝑽 _ {\tau}^{0}$): (1) *Correct specification (*$𝑽 _ {\tau}^{c}$): Write $e = Y - X^{\prime}\beta _ {\tau}$ and expand $\psi _ {\tau}^{2} = (\tau - \mathbb{1}\lbrace e \lt 0\rbrace)^{2} = \tau^{2} - 2\tau\mathbb{1}\lbrace e \lt 0\rbrace + \mathbb{1}\lbrace e \lt 0\rbrace = \tau^{2} + (1 - 2\tau)\mathbb{1}\lbrace e \lt 0\rbrace$. Under $ℚ _ {\tau}[Y \mid X] = X^{\prime}\beta _ {\tau}$ and `Theorem 24.3`'s conditional density $f _ {\tau}(\cdot \mid X)$ (which ensures $ℙ[e = 0 \mid X] = 0$ $P _ {X}$-a.s.; if $ℙ[e = 0 \mid X] \gt 0$, then $ℙ[e \lt 0 \mid X] \in [\tau - ℙ[e = 0 \mid X], \tau]$ may differ from $\tau$, and when it does the formula fails for $\tau \ne 1/2$), we have $𝔼[\mathbb{1}\lbrace e \lt 0\rbrace \mid X] = ℙ[e \le 0 \mid X] - ℙ[e = 0 \mid X] = \tau$ $P _ {X}$-a.s., whence $𝔼[\psi _ {\tau}^{2} \mid X] = \tau^{2} + (1 - 2\tau)\tau = \tau(1 - \tau)$ $P _ {X}$-a.s. Under $𝔼\Vert X\Vert^{2} \lt \infty$, `Theorem 2.1` and `Theorem 2.3` give $\Omega _ {\tau} = 𝔼[XX^{\prime}\psi _ {\tau}^{2}] = 𝔼[XX^{\prime}𝔼[\psi _ {\tau}^{2} \mid X]] = \tau(1 - \tau)𝔼[XX^{\prime}] = \tau(1 - \tau)𝑸$, so $𝑽 _ {\tau} = 𝑸 _ {\tau}^{-1}\Omega _ {\tau}𝑸 _ {\tau}^{-1} = \tau(1 - \tau)𝑸 _ {\tau}^{-1}𝑸𝑸 _ {\tau}^{-1} = 𝑽 _ {\tau}^{c}$. (2) *Quantile independence (*$𝑽 _ {\tau}^{0}$): Assuming further $f _ {\tau}(0 \mid X) = f _ {\tau}(0) \gt 0$ $P _ {X}$-a.s. and $𝑸 = 𝔼[XX^{\prime}] \gt 0$, (24.19) gives $𝑸 _ {\tau} = f _ {\tau}(0)𝑸$ with inverse $𝑸 _ {\tau}^{-1} = f _ {\tau}(0)^{-1}𝑸^{-1}$, so $𝑽 _ {\tau}^{c}$ collapses to $\tau(1 - \tau)(f _ {\tau}(0)^{-1}𝑸^{-1})𝑸(f _ {\tau}(0)^{-1}𝑸^{-1}) = \frac{\tau(1 - \tau)}{f _ {\tau}(0)^{2}}𝑸^{-1} = 𝑽 _ {\tau}^{0}$ (recovering `hansen_2022_probabilitystatistics :: Theorem 11.9` and van der Vaart (1998, Corollary 21.5) when $X \equiv 1$).

**Note.** The derivation under correct specification appears in the paragraph immediately preceding the numbered summary. Here $𝑸 = 𝔼[X X^{\prime}]$ denotes the regressor second-moment matrix defined in the derivation paragraph. Section 24.7 Asymptotic Distribution. Source passage: Ch_24/Ch_24.md, lines 360-364; proof lines 358-358; manuscript p. 799.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch24/QuantileRegression.lean#L685-L777)

---

[Previous part](part_01.md) · [Next part](part_03.md)
