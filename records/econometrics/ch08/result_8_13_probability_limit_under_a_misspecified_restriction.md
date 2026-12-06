[Econometrics: records](../README.md) / [`ch08`](README.md)

### Result (8.13 probability limit under a misspecified restriction)

**Depends on:** Definition (8.5 minimum distance estimator), Definition (8.1 linear constraints), Assumption 8.2, Result (8.5 minimum distance solution)

**Regime.** Fixed linear restriction with a possibly different true right-hand side, consistent unrestricted estimator and convergent weight. Section 8.13 adds no moment condition.

**Delivers.** Probability limit of the minimum distance estimator and its asymptotic bias under an incorrect restriction.

**Statement.**

$$
    \widetilde{\beta} _ {\mathrm{md}} \underset{p}{\longrightarrow} \beta _ {\mathrm{md}}^{\ast}=\beta-𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1}\left(𝒄^{\ast}-𝒄\right) \text {. } \qquad (8.38)
$$

The second term, $𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1}\left(𝒄^{\ast}-𝒄\right)$, shows that imposing an incorrect constraint leads to inconsistency - an asymptotic bias. We can call the limiting value $\beta _ {\mathrm{md}}^{\ast}$ the minimum-distance projection coefficient or the pseudo-true value implied by the restriction.

**Referenced equations:**

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

$$
    \begin{aligned}
    & \widetilde{\beta} _ {\mathrm{md}}=\widehat{\boldsymbol{\beta}}-\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) . \qquad (8.23)
    \end{aligned}
$$

**Proof.**
What are the consequences for a constrained estimator $\widetilde{\beta}$ if the constraint (8.1) is incorrect? To be specific suppose that the truth is

$$
    𝑹^{\prime} \beta=𝒄^{\ast}
$$

where $𝒄^{\ast}$ is not necessarily equal to $𝒄$.

One answer is to apply formula (8.23) to find that

$$
    \widetilde{\beta} _ {\mathrm{md}} \underset{p}{\longrightarrow} \beta _ {\mathrm{md}}^{\ast}=\beta-𝑾^{-1} 𝑹\left(𝑹^{\prime} 𝑾^{-1} 𝑹\right)^{-1}\left(𝒄^{\ast}-𝒄\right) \text {. } \qquad (8.38)
$$

**Note (addendum).** Mathematical completion: Assume `Assumption 7.1` (so $\widehat{\beta} \xrightarrow{p} \beta$ and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) \to 1$ by `Theorem 7.1`), `Assumption 8.2` ($\widehat{𝑾} \xrightarrow{p} 𝑾 \gt 0$), and $𝑹 \in ℝ^{k \times q}$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, setting $𝒄^{\ast} := 𝑹^{\prime}\beta \in ℝ^{q}$. Because $𝑾^{-1} \gt 0$ and $𝑹^{\prime}𝑾^{-1}𝑹 \gt 0$ (`Theorem A.4`), applying the Continuous Mapping Theorem (`Theorem 6.6`) to $(\widehat{𝑾}, \widehat{\beta}) \xrightarrow{p} (𝑾, \beta)$ in (8.23) gives $\widetilde{\beta} _ {\mathrm{md}} \xrightarrow{p} \beta - 𝑾^{-1}𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}(𝑹^{\prime}\beta - 𝒄) = \beta _ {\mathrm{md}}^{\ast}$. Since $𝑾^{-1}𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}$ has full column rank $q$, the asymptotic bias $-𝑾^{-1}𝑹(𝑹^{\prime}𝑾^{-1}𝑹)^{-1}(𝒄^{\ast} - 𝒄)$ equals ${0}$ if and only if $𝒄^{\ast} = 𝒄$; moreover, CLS ($𝑾 = 𝑸 _ {X X}$) and EMD ($𝑾 = 𝑽 _ {\beta}^{-1}$ under ${\Omega \gt 0}$ and $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$) have the same limit if and only if $(𝑸 _ {XX}^{-1}𝑹(𝑹^{\prime}𝑸 _ {XX}^{-1}𝑹)^{-1} - 𝑽 _ {\beta}𝑹(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1})(𝒄^{\ast} - 𝒄) = 0$; this holds under homoskedasticity and whenever $q = k$ (then every $𝑾$ gives the same limit), and under heteroskedasticity it can fail but need not (e.g. $X _ {1}$ Rademacher independent of $X _ {2} \in \lbrace0, \pm\sqrt{2}\rbrace$ with $ℙ(X _ {2} = 0) = 1/2$, $𝔼[e \mid X] = 0$, $𝔼[e^{2} \mid X] = X _ {2}^{2}$ and $𝑹 = (0, 1)^{\prime}$ give $𝑸 _ {X X} = 𝑰 _ {2}$, $\Omega = \mathop{\mathrm{diag}}\nolimits(1, 2)$ and equal limits).

**Note.** Section 8.13 specifies the true right-hand side and obtains the limit by applying the closed-form estimator (8.23). Section 8.13 Misspecification. Source passage: Ch_08/Ch_08.md, lines 825-829; proof lines 813-819, 823-827; manuscript p. 213.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/AsymptoticMDAndNonlinear.lean#L425-L489)
