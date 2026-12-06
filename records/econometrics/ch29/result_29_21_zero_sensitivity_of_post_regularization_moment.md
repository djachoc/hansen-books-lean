[Econometrics: records](../README.md) / [`ch29`](README.md)

### Result (29.21 zero sensitivity of post-regularization moment)

**Depends on:** Definition (29.20 high-dimensional treatment model and auxiliary reduced forms), Definition (29.21 partialing-out equation), Definition (29.21 moment condition sensitivity)

**Regime.** Linear treatment model (29.22) and auxiliary projection (29.23) with E[V &#124; X] = 0.

**Delivers.** Zero derivative (Neyman orthogonality) of the partialled-out moment condition m_PR(theta, beta) with respect to beta.

**Statement.**
In contrast, the moment condition for $\theta$ based on (29.25) is

$$
    \begin{aligned}
    m _ {\mathrm{PR}}(\theta, \beta) & =𝔼\left[\left(D-X^{\prime} \gamma\right)\left(Y-X^{\prime} \eta-\left(D-X^{\prime} \gamma\right) \theta\right)\right] \cr
    & =𝔼\left[\left(D-X^{\prime} \gamma\right)\left(Y-D \theta-X^{\prime} \beta\right)\right] .
    \end{aligned}
$$

Its **sensitivity** with respect to $\beta$ is

$$
    \frac{\partial}{\partial \beta} m _ {\mathrm{PR}}(\theta, \beta)=-𝔼\left[\left(D-X^{\prime} \gamma\right) X^{\prime}\right]=-𝔼\left[V X^{\prime}\right]=0 .
$$

**Referenced equations:**

$$
    \begin{aligned}
    D & =X^{\prime} \gamma+V  \qquad (29.23)\cr
    𝔼[V \mid X] & =0 .
    \end{aligned}
$$

$$
    Y-X^{\prime} \eta=\left(D-X^{\prime} \gamma\right) \theta+e . \qquad (29.25)
$$

**Proof.**
This equals zero because $V$ is a regression error as specified in (29.23) and thus uncorrelated with $X$.

**Note (addendum).** Mathematical completion (full joint Neyman orthogonality in $(\eta, \gamma)$ and quadratic bias bound): Because `Procedure (29.21 post-regularization Lasso estimator)` estimates *both* $\eta$ and $\gamma$ (rather than $\beta$ with $\gamma$ known), Neyman orthogonality (Chernozhukov et al. (2018, Definition 2.1) and Chernozhukov et al. (2018, Theorem 4.1)) must be verified jointly with respect to the full nuisance pair $\widetilde{\eta} := (\eta, \gamma) \in ℝ^{p} \times ℝ^{p}$ in the Robinson (1988) score $\psi(W; \theta, \eta, \gamma) := (D - X^{\prime}\gamma)(Y - X^{\prime}\eta - (D - X^{\prime}\gamma)\theta)$. Assuming $𝔼[Y^{2} + D^{2} + \Vert X\Vert _ {2}^{2}] \lt \infty$, let $(\theta _ {0}, \eta _ {0}, \gamma _ {0})$ denote the true parameters ($D - X^{\prime}\gamma _ {0} = V$, $Y - X^{\prime}\eta _ {0} - (D - X^{\prime}\gamma _ {0})\theta _ {0} = U - V\theta _ {0} = e$, with $𝔼[VX^{\prime}] = 0$ by (29.23) and $𝔼[eX^{\prime}] = 𝔼[𝔼[e \mid D, X]X^{\prime}] = 0$ by (29.22)). Differentiating $𝔼[\psi(W; \theta _ {0}, \eta, \gamma)]$ at $(\eta _ {0}, \gamma _ {0})$ gives both $\frac{\partial}{\partial\eta^{\prime}}𝔼[\psi(W; \theta _ {0}, \eta _ {0}, \gamma _ {0})] = -𝔼[(D - X^{\prime}\gamma _ {0})X^{\prime}] = -𝔼[VX^{\prime}] = 0$ *and* $\frac{\partial}{\partial\gamma^{\prime}}𝔼[\psi(W; \theta _ {0}, \eta _ {0}, \gamma _ {0})] = -𝔼[(Y - X^{\prime}\eta _ {0} - 2(D - X^{\prime}\gamma _ {0})\theta _ {0})X^{\prime}] = -𝔼[(e - V\theta _ {0})X^{\prime}] = 0$. Better still, for *any* perturbed $(\eta, \gamma) \in ℝ^{p} \times ℝ^{p}$, substituting $D - X^{\prime}\gamma = V - X^{\prime}(\gamma - \gamma _ {0})$ and $Y - X^{\prime}\eta - (D - X^{\prime}\gamma)\theta _ {0} = e - X^{\prime}((\eta - \eta _ {0}) - \theta _ {0}(\gamma - \gamma _ {0}))$ yields the exact finite-difference bilinear identity $𝔼[\psi(W; \theta _ {0}, \eta, \gamma)] = (\gamma - \gamma _ {0})^{\prime}𝔼[XX^{\prime}]\bigl((\eta - \eta _ {0}) - \theta _ {0}(\gamma - \gamma _ {0})\bigr)$, confirming that all first-order nuisance bias vanishes identically and only second-order product errors remain.

**Note.** The orthogonality justification immediately follows the display. Section 29.21 Post-Regularization Lasso. Source passage: Ch_29/Ch_29.md, lines 861-874; proof lines 876-876; manuscript p. 948.

**Note (references).** (1) Chernozhukov, Victor, Denis Chetverikov, Mert Demirer, Esther Duflo, Christian B. Hansen, Whitney Newey, and James Robins (2018): “Double/debiased machine learning for treatment and structural parameters,” *The Econometrics Journal*, 21, C1-C68. · [DOI 10.1111/ectj.12097](https://doi.org/10.1111/ectj.12097) (2) Robinson, Peter R. (1988) “Root-n-consistent semiparametric regression,” *Econometrica*, 56, 931-954. · [DOI 10.2307/1912705](https://doi.org/10.2307/1912705)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/PostRegularization.lean#L21-L67)
