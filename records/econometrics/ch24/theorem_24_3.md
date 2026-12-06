[Econometrics: records](../README.md) / [`ch24`](README.md)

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
