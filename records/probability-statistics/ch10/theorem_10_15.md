[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.15

**Depends on:** Definition 10.2, Theorem 10.5, Definition 10.6, Definition 10.7

**Regime.** Mis-specified parametric model, no moment condition stated.

**Delivers.** The source asserts failure of the information matrix equality under mis-specification.

**Statement.**
**Theorem 10.15** Under mis-specification, $ℐ _ {\theta} \neq ℋ _ {\theta}$.

**Referenced equations:**

$$
    \begin{aligned}
    -\left.\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} 𝔼\left[\frac{f(X \mid \theta)}{f\left(X \mid \theta _ {0}\right)}\right]\right\vert _ {\theta=\theta _ {0}} & =-\left.\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \int \frac{f(x \mid \theta)}{f\left(x \mid \theta _ {0}\right)} f\left(x \mid \theta _ {0}\right) d x\right\vert _ {\theta=\theta _ {0}} \cr
    & =-\left.\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \int f(x \mid \theta) d x\right\vert _ {\theta=\theta _ {0}}  \qquad (10.5)\cr
    & =-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} 1 \cr
    & =0 .
    \end{aligned}
$$

**Proof.**
One important implication of mis-specification concerns the information matrix equality. If we examine the proof of Theorem 10.5, the assumption of correct specification is used in equation (10.5) where the model density evaluated at the true parameter cancels the true density. Under mis-specification this cancellation does not occur. A consequence is that the information matrix equality fails.

**Note (addendum).** The theorem states I_θ ≠ H_θ unconditionally under mis-specification, which holds in general rather than universally: for example, fitting N(μ, 1) to any nonnormal distribution with variance 1 yields I_μ = H_μ = 1 despite mis-specification.

**Note (addendum).** Mathematical completion: Complementing the preceding note with the exact mis-specification discrepancy formula (White (1982, Theorem 3.2)), let $g = dP _ {0}/d\mu$ be the true density, let $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ be an interior pseudo-true maximizer of $\ell(\theta) = 𝔼 _ {g}[\log f(X \mid \theta)]$, and assume an open neighborhood $U \subseteq \Theta$ of $\theta _ {0}$ on which $\lbrace x : g(x) \gt 0\rbrace \subseteq \lbrace x : f(x \mid \theta) \gt 0\rbrace$, $\theta \mapsto f(x \mid \theta)$ is $C^{2}$, and $\nabla _ {\theta}\log f(X \mid \theta)$ and $\nabla _ {\theta}^{2}\log f(X \mid \theta)$ admit $L^{1}(P _ {0})$ envelopes on $U$ with $𝔼 _ {g}\Vert S\Vert^{2} \lt \infty$. Then $𝔼 _ {g}[S] = \nabla _ {\theta}\ell(\theta _ {0}) = 0$ (so $ℐ _ {\theta} = 𝔼 _ {g}[SS'] = \mathop{\mathrm{var}}\nolimits _ {g}[S]$ still holds), and taking $𝔼 _ {g}[\cdot]$ of the quotient-rule identity $-\nabla _ {\theta}^{2}\log f(X \mid \theta _ {0}) = -f(X \mid \theta _ {0})^{-1}\nabla _ {\theta}^{2} f(X \mid \theta _ {0}) + SS'$ via `Result (10.7 expected single-observation Hessian)` yields $ℋ _ {\theta} - ℐ _ {\theta} = -𝔼 _ {g}[f(X \mid \theta _ {0})^{-1}\nabla _ {\theta}^{2} f(X \mid \theta _ {0})] = -\int _ {\lbrace f(\cdot \mid \theta _ {0}) \gt 0\rbrace} \nabla _ {\theta}^{2} f(x \mid \theta _ {0})\frac{g(x)}{f(x \mid \theta _ {0})}\thinspace d\mu(x)$. Thus $ℐ _ {\theta} = ℋ _ {\theta}$ holds if and only if $𝔼 _ {g}[f(X \mid \theta _ {0})^{-1}\nabla _ {\theta}^{2} f(X \mid \theta _ {0})] = 0$, which generically fails when $g \ne f(\cdot \mid \theta _ {0})$ (for instance, in `Example (10.19 robust exponential variance)` with $\lambda _ {0} = 𝔼 _ {g}[X] \gt 0$, $ℋ _ {\lambda} - ℐ _ {\lambda} = (\lambda _ {0}^{2} - \mathop{\mathrm{var}}\nolimits _ {g}[X])/\lambda _ {0}^{4} \ne 0$ whenever $\mathop{\mathrm{var}}\nolimits _ {g}[X] \ne (𝔼 _ {g}[X])^{2}$—the population basis for White's information matrix test in White (1982, Theorem 4.1) and for Takeuchi's mis-specification-robust information penalty $2\mathop{\mathrm{tr}}\nolimits(ℋ _ {\theta}^{-1}ℐ _ {\theta}) \ne 2m$ in `hansen_2022_econometrics :: Theorem 28.4`).

**Note.** The preceding paragraph points to the density cancellation in (10.5). Section 10.18 Distribution of the MLE under Mis-Specification. Source passage: Ch_10/Ch_10.md, lines 1056-1056; proof lines 1054-1054; manuscript p. 215.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) White, Halbert (1982): “Maximum likelihood estimation of misspecified models,” *Econometrica*, 50, 1-25. · [DOI 10.2307/1912526](https://doi.org/10.2307/1912526)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/HessianAndCramerRao.lean#L553-L627)
