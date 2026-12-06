[Econometrics: records](../README.md) / [`ch24`](README.md)

### Theorem 24.1

**Depends on:** Definition 24.1, Definition (24.2 median regression model), Definition (24.2 linear median regression model), Definition (24.2 sign function)

**Regime.** continuous unconditional distribution of Y or conditional distribution F(y &#124; x) continuous in y; E&#124;Y&#124; < infty for L1-loss minimization; linear conditional median med[Y &#124; X] = X'beta for (24.6)

**Delivers.** zero-expected-sign characterizations and L1-loss minimization representations of the unconditional median, conditional median, and linear median regression coefficient

**Statement.**
**Theorem 24.1** Assume $Y$ is continuously distributed. Then the median $m$ satisfies

$$
    𝔼[\mathop{\mathrm{sgn}}\nolimits(Y-m)]=0 . \qquad (24.2)
$$

If in addition $𝔼\vert Y\vert\lt\infty$ it satisfies

$$
    m=\underset{\theta}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\vert Y-\theta\vert . \qquad (24.3)
$$

If the conditional distribution $F(y \mid x)$ of $Y$ given $X=x$ is continuous in $y$ the conditional median error $e=Y-m(X)$ satisfies

$$
    𝔼[\mathop{\mathrm{sgn}}\nolimits(e) \mid X]=0 . \qquad (24.4)
$$

If in addition $𝔼\vert Y\vert\lt\infty$ the conditional median satisfies

$$
    m(x)=\underset{\theta}{\mathop{\mathrm{argmin}}\nolimits} 𝔼[\vert Y-\theta\vert \mid X=x] . \qquad (24.5)
$$

If ( $Y, X$ ) satisfy the linear median regression model (24.1) and $E\vert Y\vert\lt\infty$ then the coefficient $\beta$ satisfies

$$
    \beta=\underset{b}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\left\vert Y-X^{\prime} b\right\vert . \qquad (24.6)
$$

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta+e  \qquad (24.1)\cr
    \mathop{\mathrm{med}}\nolimits[e \mid X] & =0 .
    \end{aligned}
$$

**Proof.**
Since $ℙ[Y=m]=0$,

$$
    𝔼[\mathop{\mathrm{sgn}}\nolimits(Y-m)]=𝔼[\mathbb{1}\lbrace Y\gt m\rbrace]-𝔼[\mathbb{1}\lbrace Y\lt m\rbrace]=ℙ[Y\gt m]-ℙ[Y\lt m]=\frac{1}{2}-\frac{1}{2}=0
$$

which is (24.2).

Exchanging integration and differentiation

$$
    \frac{d}{d \theta} 𝔼\vert Y-\theta\vert=𝔼\left[\frac{d}{d \theta}\vert Y-\theta\vert\right]=𝔼[\mathop{\mathrm{sgn}}\nolimits(Y-\theta)]=0,
$$

the final equality at $\theta=m$ by (24.2). This is the first order condition for an optimum. Since $𝔼[\mathop{\mathrm{sgn}}\nolimits(Y-\theta)]=$ $1-2 ℙ[Y\lt\theta]$ is globally decreasing in $\theta$, the second order condition shows that $m$ is the unique minimizer. This is (24.3).

(24.4) and (24.5) follow by similar arguments using the conditional distribution. (24.6) follows from (24.5) under the assumption that $\mathop{\mathrm{med}}\nolimits[Y \mid X]=X^{\prime} \beta$.

**Note (printed slip).** In the proof of (24.3), the display prints $\text{"}𝔼[\frac{d}{d \theta}\vert Y-\theta\vert]=𝔼[\mathop{\mathrm{sgn}}\nolimits(Y-\theta)]$", omitting the minus sign from applying the chain rule to $\vert Y-\theta\vert$.

**Note (addendum).** The proof argues that because $𝔼[\mathop{\mathrm{sgn}}\nolimits(Y-\theta)]=1-2ℙ[Y\lt\theta]$ is globally decreasing in $\theta$, the second-order condition makes $m$ the unique minimizer. Because the derivative of $𝔼\vert Y-\theta\vert$ has the opposite sign, a decreasing first derivative would correspond to a maximizer rather than a minimizer.

**Note (addendum).** Mathematical completion (complete directional-derivative proof and uniqueness hypotheses): (1) *Uniqueness caveat*: Mere continuity of $F$ implies $ℙ[Y = \theta] = 0$ (so (24.2) holds at every solution of $F(m) = 1/2$), but does *not* imply $m$ is the unique minimizer in (24.3): for $f(y) = \frac{1}{2}\mathbb{1} _ {[-2,-1]\cup[1,2]}(y)$, $F$ is continuous yet $F(\theta) = 1/2$ for all $\theta \in [-1, 1]$, giving $\mathop{\mathrm{argmin}}\nolimits _ {\theta}𝔼\vert Y - \theta\vert = [-1, 1]$. (2) *General distribution derivation of (24.3)*: Assume $𝔼\vert Y\vert \lt \infty$ (allowing arbitrary discontinuous $F$). Since $\vert Y - \theta\vert \le \vert Y\vert + \vert\theta\vert \in L^{1}$, $R(\theta) := 𝔼\vert Y - \theta\vert$ is finite and convex on $ℝ$. For $h \gt 0$, $\frac{\vert Y - (\theta + h)\vert - \vert Y - \theta\vert}{h}$ is bounded in $[-1, 1]$ and converges pointwise as $h \downarrow 0$ to $\mathbb{1}\lbrace Y \le \theta\rbrace - \mathbb{1}\lbrace Y \gt \theta\rbrace = 2\mathbb{1}\lbrace Y \le \theta\rbrace - 1$, while $\frac{\vert Y - \theta\vert - \vert Y - (\theta - h)\vert}{h} \to \mathbb{1}\lbrace Y \lt \theta\rbrace - \mathbb{1}\lbrace Y \ge \theta\rbrace = 2\mathbb{1}\lbrace Y \lt \theta\rbrace - 1$. By Lebesgue's Dominated Convergence Theorem (`hansen_2022_probabilitystatistics :: Theorem A.26`), the right and left derivatives are $R _ {+}^{\prime}(\theta) = 2F(\theta) - 1$ and $R _ {-}^{\prime}(\theta) = 2F(\theta-) - 1$. By convexity of $R$, $\theta^{\ast} \in \mathop{\mathrm{argmin}}\nolimits _ {\theta \in ℝ} R(\theta) \iff R _ {-}^{\prime}(\theta^{\ast}) \le 0 \le R _ {+}^{\prime}(\theta^{\ast}) \iff F(\theta^{\ast}-) \le 1/2 \le F(\theta^{\ast})$ (`hansen_2022_probabilitystatistics :: Definition (11.13 quantile interval)`), and $\theta^{\ast} = m$ is the *unique* minimizer if and only if $F(m - \varepsilon) \lt 1/2 \lt F(m + \varepsilon)$ for all ${\varepsilon \gt 0}$ (when $F$ is continuous at $\theta$, $R^{\prime}(\theta) = 2F(\theta) - 1 = -𝔼[\mathop{\mathrm{sgn}}\nolimits(Y - \theta)]$ is continuous and nondecreasing, correcting the printed sign slip). (3) *Conditional and linear parts (24.4)–(24.6)*: Applying the unconditional result to a regular conditional distribution $\kappa _ {Y \mid X}(x, \cdot)$ (since $𝔼\vert Y\vert \lt \infty \implies 𝔼[\vert Y\vert \mid X = x] \lt \infty$ for $P _ {X}$-a.e. $x$) yields (24.4) $P _ {X}$-a.s. when $F(\cdot \mid X)$ is continuous at $m(X)$ and (24.5) with unique minimizer $m(x)$ iff $F(m(x) - \varepsilon \mid x) \lt 1/2 \lt F(m(x) + \varepsilon \mid x)$ (${\forall \varepsilon \gt 0}$). For (24.6), finite-valuedness of $𝔼\vert Y - X^{\prime}b\vert$ for all $b \in ℝ^{k}$ additionally requires $𝔼\Vert X\Vert \lt \infty$ (counterexample: $\beta = 0$, $Y = e \sim \mathrm{Laplace}(0, 1) \perp X \sim \mathrm{Cauchy}(0, 1)$ has $𝔼\vert Y\vert = 1 \lt \infty$ yet $𝔼\vert Y - Xb\vert = +\infty$ for all $b \ne 0$); under $𝔼\vert Y\vert \lt \infty$ and $𝔼\Vert X\Vert \lt \infty$, `Theorem 2.1` and (24.5) give $𝔼\vert Y - X^{\prime}b\vert = 𝔼[𝔼[\vert Y - X^{\prime}b\vert \mid X]] \ge 𝔼[𝔼[\vert Y - X^{\prime}\beta\vert \mid X]] = 𝔼\vert Y - X^{\prime}\beta\vert$, with unique minimizer $\beta$ when $F(\cdot \mid X)$ is strictly increasing across ${1}/2$ $P _ {X}$-a.s. and $ℙ[X^{\prime}d = 0] \lt 1$ for all $d \ne 0$.

**Note.** Section 24.2 Median Regression. Source passage: Ch_24/Ch_24.md, lines 56-84; proof lines 636-652; manuscript p. 790.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch24/QuantileRegression.lean#L533-L551). Also: [`theorem_24_1`](../../../lean/Hansen_METRICS/Ch24/QuantileRegression.lean#L431-L472)
