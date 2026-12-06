[Econometrics: records](../README.md) / [`ch24`](README.md)

### Theorem 24.2

**Depends on:** Definition (24.4 quantile and quantile operator), Definition 24.2, Definition (24.4 quantile regression model), Definition (24.4 linear quantile regression model), Definition (24.4 check function)

**Regime.** continuous unconditional distribution of Y or conditional distribution F(y &#124; x) continuous in y; E&#124;Y&#124; < infty for check-loss minimization; linear conditional quantile Q_tau[Y &#124; X] = X'beta for (24.15)

**Delivers.** zero-expected-score characterizations and check-loss minimization representations of the unconditional quantile, conditional quantile function, and linear quantile regression coefficient

**Statement.**
**Theorem 24.2** Assume $Y$ is continuously distributed. Then the quantile $q _ {\tau}$ satisfies

$$
    𝔼\left[\psi _ {\tau}\left(Y-q _ {\tau}\right)\right]=0 . \qquad (24.11)
$$

If in addition $𝔼\vert Y\vert\lt\infty$ it satisfies

$$
    q _ {\tau}=\underset{\theta}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\left[\rho _ {\tau}(Y-\theta)\right] . \qquad (24.12)
$$

If the conditional distribution $F(y \mid x)$ of $Y$ given $X=x$ is continuous in $y$ the conditional quantile error $e=Y-q _ {\tau}(X)$ satisfies

$$
    𝔼\left[\psi _ {\tau}(e) \mid X\right]=0 . \qquad (24.13)
$$

If in addition $𝔼\vert Y\vert\lt\infty$ the conditional quantile function satisfies

$$
    q _ {\tau}(x)=\underset{\theta}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\left[\rho _ {\tau}(Y-\theta) \mid X=x\right] . \qquad (24.14)
$$

If ( $Y, X$ ) satisfy the linear quantile regression model (24.9) and $𝔼\vert Y\vert\lt\infty$ then the coefficient $\beta$ satisfies

$$
    \beta=\underset{b}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\left[\rho _ {\tau}\left(Y-X^{\prime} b\right)\right] . \qquad (24.15)
$$

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X^{\prime} \beta _ {\tau}+e  \qquad (24.9)\cr
    ℚ _ {\tau}[e \mid X] & =0 .
    \end{aligned}
$$

**Proof.**
Since $ℙ\left[Y=q _ {\tau}\right]=0$,

$$
    𝔼\left[\psi _ {\tau}\left(Y-q _ {\tau}\right)\right]=\tau-ℙ\left[Y\lt q _ {\tau}\right]=0
$$

which is (24.11).

Exchanging integration and differentiation

$$
    \frac{d}{d \theta} 𝔼\left[\rho _ {\tau}(Y-\theta)\right]=𝔼\left[\psi _ {\tau}(Y-\theta)\right]=0,
$$

the final equality at $\theta=q _ {\tau}$ by (24.11). This is the first order condition for an optimum. Since $𝔼\left[\psi _ {\tau}(Y-\theta)\right]=$ $\tau-ℙ[Y\lt\theta]$ is globally decreasing in $\theta$, the second order condition shows that $q _ {\tau}$ is the unique minimizer. This is (24.12).

(24.13) and (24.14) follow by similar arguments using the conditional distribution. (24.15) follows from (24.14) under the assumption that $ℚ _ {\tau}[Y \mid X]=X^{\prime} \beta$.

**Note (printed slip).** In the proof of (24.12), the display prints $\text{"}\frac{d}{d \theta}𝔼[\rho _ {\tau}(Y-\theta)]=𝔼[\psi _ {\tau}(Y-\theta)]$", omitting the chain-rule minus sign (contrast the proof of Theorem 24.3, which includes the minus sign).

**Note (addendum).** The proof argues that because $𝔼[\psi _ {\tau}(Y-\theta)]=\tau-ℙ[Y\lt\theta]$ is globally decreasing in $\theta$, the second-order condition makes $q _ {\tau}$ the unique minimizer. Because the derivative of $𝔼[\rho _ {\tau}(Y-\theta)]$ has the opposite sign, a decreasing first derivative would correspond to a maximizer rather than a minimizer.

**Note (addendum).** Mathematical completion (complete directional-derivative proof for general CDFs and uniqueness conditions): Fix $\tau \in (0, 1)$ (at ${\tau \in \lbrace0, 1\rbrace}$, minimizers of $𝔼[\rho _ {\tau}(Y - \theta)]$ are unbounded rays or fail to exist). (1) *General distribution derivation of (24.12)*: Assume $𝔼\vert Y\vert \lt \infty$ (without requiring $F$ to be continuous). Since $0 \le \rho _ {\tau}(Y - q) \le \max(\tau, 1 - \tau)(\vert Y\vert + \vert q\vert) \in L^{1}$, $R(q) := 𝔼[\rho _ {\tau}(Y - q)]$ is finite and convex on $ℝ$. For $h \gt 0$, $\left\vert\frac{\rho _ {\tau}(Y - (q + h)) - \rho _ {\tau}(Y - q)}{h}\right\vert \le 1$; if $Y \gt q$, for $0 \lt h \lt Y - q$ the quotient equals $-\tau$, whereas if $Y \le q$, for all $h \gt 0$ we have $Y - q - h \lt 0$ and the quotient equals $1 - \tau$, so pointwise $\frac{\rho _ {\tau}(Y - (q + h)) - \rho _ {\tau}(Y - q)}{h} \to (1 - \tau)\mathbb{1}\lbrace Y \le q\rbrace - \tau\mathbb{1}\lbrace Y \gt q\rbrace = \mathbb{1}\lbrace Y \le q\rbrace - \tau$ as $h \downarrow 0$. Symmetrically, $\frac{\rho _ {\tau}(Y - q) - \rho _ {\tau}(Y - (q - h))}{h} \to (1 - \tau)\mathbb{1}\lbrace Y \lt q\rbrace - \tau\mathbb{1}\lbrace Y \ge q\rbrace = \mathbb{1}\lbrace Y \lt q\rbrace - \tau$ as $h \downarrow 0$ with bound ${\le 1}$. By Lebesgue's Dominated Convergence Theorem (`hansen_2022_probabilitystatistics :: Theorem A.26`), $R _ {+}^{\prime}(q) = F(q) - \tau$ and $R _ {-}^{\prime}(q) = F(q-) - \tau$. By convexity of $R$, $q^{\ast} \in \mathop{\mathrm{argmin}}\nolimits _ {q \in ℝ} R(q) \iff R _ {-}^{\prime}(q^{\ast}) \le 0 \le R _ {+}^{\prime}(q^{\ast}) \iff F(q^{\ast}-) \le \tau \le F(q^{\ast})$ (Koenker (2005, Section 1.3); van der Vaart (1998, Example 5.4)), so $\mathop{\mathrm{argmin}}\nolimits _ {q \in ℝ} R(q) = [q(\tau), q^{+}(\tau)]$, and $q^{\ast} = q _ {\tau}$ is the *unique* minimizer if and only if $F$ is strictly increasing across $\tau$, i.e. $F(q _ {\tau} - \varepsilon) \lt \tau \lt F(q _ {\tau} + \varepsilon)$ for every ${\varepsilon \gt 0}$ (mere continuity of $F$ does not exclude a flat plateau $F \equiv \tau$ on $[a, b]$ with $a \lt b$; when $F$ is continuous at $q$, $R^{\prime}(q) = F(q) - \tau = -𝔼[\psi _ {\tau}(Y - q)]$ is continuous and nondecreasing, correcting the printed sign slip). (2) *Conditional and linear parts (24.13)–(24.15)*: Applying the unconditional result to a regular conditional distribution $\kappa _ {Y \mid X}(x, \cdot)$ under $𝔼\vert Y\vert \lt \infty$ yields (24.13) $P _ {X}$-a.s. when $ℙ[Y = q _ {\tau}(X) \mid X] = 0$ a.s. and (24.14) with unique conditional minimizer iff $F(q _ {\tau}(x) - \varepsilon \mid x) \lt \tau \lt F(q _ {\tau}(x) + \varepsilon \mid x)$ (${\forall \varepsilon \gt 0}$). For (24.15), finite-valuedness of $𝔼[\rho _ {\tau}(Y - X^{\prime}b)]$ on $ℝ^{k}$ additionally requires $𝔼\Vert X\Vert \lt \infty$; under $𝔼\vert Y\vert \lt \infty$ and $𝔼\Vert X\Vert \lt \infty$, `Theorem 2.1` and (24.14) give $𝔼[\rho _ {\tau}(Y - X^{\prime}b)] = 𝔼[𝔼[\rho _ {\tau}(Y - X^{\prime}b) \mid X]] \ge 𝔼[\rho _ {\tau}(Y - X^{\prime}\beta _ {\tau})]$, with unique minimizer $\beta _ {\tau}$ when $F(\cdot \mid X)$ is strictly increasing across $\tau$ $P _ {X}$-a.s. (e.g. $f _ {e \mid X}(0 \mid X) \gt 0$ a.s.) and $ℙ[X^{\prime}d = 0] \lt 1$ for all $d \ne 0$ (implied by $𝔼[XX^{\prime}] \gt 0$).

**Note.** Section 24.4 Quantile Regression. Source passage: Ch_24/Ch_24.md, lines 214-242; proof lines 654-670; manuscript p. 795.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Koenker, Roger (2005): *Quantile Regression*, Cambridge University Press. · [DOI 10.1017/cbo9780511754098](https://doi.org/10.1017/cbo9780511754098) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch24/QuantileRegression.lean#L514-L531). Also: [`theorem_24_2`](../../../lean/Hansen_METRICS/Ch24/QuantileRegression.lean#L368-L405)
