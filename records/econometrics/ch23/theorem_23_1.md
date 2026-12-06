[Econometrics: records](../README.md) / [`ch23`](README.md)

### Theorem 23.1

**Depends on:** Definition (23.3 nonlinear least squares estimator), Assumption 23.1, Theorem 22.3, Result (Loève's cr Inequality B.5)

**Regime.** i.i.d. sample; continuous regression function on compact parameter space with square-integrable envelope and unique minimizer; inherited: Assumption 23.1.

**Delivers.** Consistency in probability $\widehat{\theta} \xrightarrow{p} \theta _ {0}$ of the NLLS estimator as $n \to \infty$.

**Statement.**
**Theorem 23.1 Consistency of NLLS Estimator**
If Assumption 23.1 holds then $\widehat{\theta} \xrightarrow[p]{ } \theta _ {0}$ as $n \rightarrow \infty$.

**Referenced equations:**

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert^{r} \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert^{r} \qquad (\text{B.5})
$$

**Proof.**
We appeal to Theorem 22.3 which holds under five conditions. Conditions 1, 2, 4, and 5 are satisfied directly by Assumption 23.1, parts 1, 2, 5, and 6. To verify condition 3, observe that by the $c _ {r}$ inequality (B.5) and $\vert m(X, \theta)\vert \leq m(X)$

$$
    (Y-m(X, \theta))^{2} \leq 2 Y^{2}+2 m(X)^{2} .
$$

The right side has finite expectation under Assumptions 23.1, parts 3 and 4. We conclude that $\widehat{\theta} \xrightarrow[p]{ } \theta _ {0}$ as stated.

**Note (addendum).** Mathematical completion (valid proof with exact envelope and compactness details): Two details make the reduction to `Theorem 22.3` for $\rho(Y, X, \theta) := (Y - m(X, \theta))^{2}$ completely rigorous: (1) *Exact inequality reference*: equation (B.5) in `Result (Loève's cr Inequality B.5)` applies to $0 \lt r \le 1$ without a prefactor, whereas for $r = 2 \ge 1$ and $m = 2$ terms the factor $2 = 2^{2-1}$ comes from (B.6)–(B.7) of `Result (Loève's cr Inequality B.5)` (equivalently `Result (c2 Inequality B.10)`, $(a - b)^{2} \le 2a^{2} + 2b^{2}$), yielding $0 \le \rho(Y, X, \theta) \le 2Y^{2} + 2m(X, \theta)^{2} \le 2Y^{2} + 2m(X)^{2} =: G(Y, X)$ with $𝔼[G(Y, X)] = 2𝔼[Y^{2}] + 2𝔼[m(X)^{2}] \lt \infty$ by `Assumption 23.1` Parts 3–4; (2) *Carathéodory continuity and measurable selection*: since $\theta \mapsto m(X, \theta)$ is a.s. continuous on compact $\Theta$ (`Assumption 23.1` Parts 2 and 5) and $u \mapsto (Y - u)^{2}$ is continuous, $\theta \mapsto \rho(Y, X, \theta)$ is a.s. continuous on $\Theta$ and admits a measurable minimizer $\widehat{\theta} \in \mathop{\mathrm{argmin}}\nolimits _ {\theta \in \Theta} S _ {n}(\theta)$ (Jennrich (1969, Lemma 2 and Theorem 6)), so `Theorem 22.3` gives $\widehat{\theta} \xrightarrow{p} \theta _ {0}$. Compactness in `Assumption 23.1` Part 5 cannot be dropped without further tail control even when Parts 1–4 and 6 all hold under correct specification: let $X _ {i} \stackrel{\text{i.i.d.}}{\sim} \mathrm{Uniform}(0, 1)$, $Y _ {i} \stackrel{\text{i.i.d.}}{\sim} \mathrm{Rademacher}(\lbrace\pm 1\rbrace)$ independent of $X _ {i}$, $\Theta = [0, \infty)$, and $m(x, \theta) = \sin(2\pi\theta x)$ ($\theta _ {0} = 0$, $\vert m\vert \le 1$, and $S(\theta) = 1 + \frac{1}{2}(1 - \frac{\sin(4\pi\theta)}{4\pi\theta}) \gt 1 = S(0)$ for all ${\theta \gt 0}$); because $(X _ {1}, \dots, X _ {n})$ are $ℚ$-linearly independent a.s., Kronecker's density theorem gives $\inf _ {\theta \ge 0} S _ {n}(\theta) = 0$ a.s., forcing any approximate NLLS minimizer to diverge to $+\infty$ rather than $\theta _ {0} = 0$ (Wu (1981, Example 1)).

**Note.** Section 23.4 Asymptotic Distribution. Source passage: Ch_23/Ch_23.md, lines 167-168; proof lines 473-479; manuscript p. 777.

**Note (references).** (1) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731) (2) Wu, Chien-Fu (1981): “Asymptotic theory of nonlinear least squares estimation,” *The Annals of Statistics*, 9, 501-513. · [DOI 10.1214/aos/1176345455](https://doi.org/10.1214/aos/1176345455)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch23/NonlinearLeastSquares.lean#L42-L73)
