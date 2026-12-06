[Econometrics: records](../README.md) / [`ch25`](README.md)

### Result (25.6 concavity of expected log-likelihood and uniqueness of pseudo-true value)

**Depends on:** Definition (25.5 log-link derivatives and inverse Mills ratio), Definition (25.6 expected log-likelihood and pseudo-true value), Definition (25.6 population Hessian matrices), Result (25.5 global concavity of probit and logit log-likelihoods)

**Regime.** random pair (Y, X) with Y in {0, 1}; log-concave link G(x) and positive-definite population Hessian condition

**Delivers.** global concavity of the population expected log-likelihood ell(beta) and uniqueness of the pseudo-true parameter beta_0 (including beta^probit and beta^logit)

**Statement.**
When the distribution function $G(x)$ is log concave (as it is for the probit and logit models) then $\ell(\beta)$ is globally concave.

Furthermore, the minimizer (25.8) is unique under the full rank condition

$$
    𝔼\left[X X^{\prime} H\left(X^{\prime} \beta _ {0}\right)\right]\gt0 . \qquad (25.9)
$$

It is important to note that the concavity of $\ell(\beta)$ and uniqueness of the maximizer $\beta _ {0}$ are properties of the model $G\left(X^{\prime} \beta\right)$ not the true distribution.

When (25.10) and/or (25.11) hold the population minimizers $\beta^{\text {probit }}$ and/or $\beta^{\text {logit }}$ are unique.

**Referenced equations:**

$$
    \beta _ {0}=\underset{\beta}{\mathop{\mathrm{argmax}}\nolimits} \ell(\beta) . \qquad (25.8)
$$

$$
    𝑸 _ {\text {logit }} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} \Lambda\left(X^{\prime} \beta^{\text {logit }}\right)\left(1-\Lambda\left(X^{\prime} \beta^{\text {logit }}\right)\right)\right]\gt0 . \qquad (25.10)
$$

$$
    𝑸 _ {\text {probit }} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} H _ {\text {probit }}\left(Z^{\prime} \beta^{\text {probit }}\right)\right]\gt0 . \qquad (25.11)
$$

**Proof.**
To see this define

$$
    𝑸(\beta)=-\frac{\partial^{2}}{\partial \beta \partial \beta^{\prime}} \ell(\beta)=𝔼\left[X X^{\prime} H\left(Z^{\prime} \beta\right)\right]
$$

and observe that $H(x)\gt0$ (by log concavity), which implies $𝑸(\beta) \geq 0$, which implies that $\ell(\beta)$ is globally concave.

**Note (printed slip).** The statement refers to 'the minimizer (25.8)' and 'the population minimizers $\beta^{\text{probit}}$ and/or $\beta^{\text{logit}}$'; read 'maximizer' and 'maximizers', since (25.8) defines an argmax of the concave expected log-likelihood.

**Note (printed slip).** Equation (25.9) prints $𝔼[X X' H(X'\beta _ 0)] \gt 0$; when $H(x) = -\frac{d^2}{dx^2}\log G(x)$ is not symmetric about zero (as in the probit model), read $𝔼[X X' H(Z'\beta _ 0)] \gt 0$ to match $𝑸(\beta) = 𝔼[X X' H(Z'\beta)]$ and (25.11).

**Note (addendum).** Mathematical completion: Global weak concavity of $\ell(\beta) = 𝔼[\log G(Z^{\prime}\beta)]$ on $\lbrace \beta \in ℝ^{k} : \ell(\beta) \gt -\infty \rbrace$ holds directly by linearity and monotonicity of $𝔼[\cdot]$ whenever $u \mapsto \log G(u)$ is concave, even before differentiating under the integral sign. To justify the twice-differentiated Hessian representation $𝑸(\beta) = -\nabla _ {\beta}^{2}\ell(\beta) = 𝔼[XX^{\prime}H(Z^{\prime}\beta)]$ (`hansen_2022_probabilitystatistics :: Result (10.7 expected single-observation Hessian)`), assume $G \in C^{2}(ℝ)$ with $0 \lt H(u) \le \bar{H} \lt \infty$ ($\bar{H} = 1/4$ for logit, $\bar{H} = 1$ for probit) and $𝔼\Vert X\Vert^{2} \lt \infty$: on any ball $B(\beta, r)$, $\Vert Zh(Z^{\prime}\tilde{\beta})\Vert \le \Vert Zh(0)\Vert + \bar{H}(\Vert\beta\Vert + r)\Vert X\Vert^{2} \in L^{1}$ and $\Vert XX^{\prime}H(Z^{\prime}\tilde{\beta})\Vert \le \bar{H}\Vert X\Vert^{2} \in L^{1}$, so the Mean Value Theorem and Dominated Convergence Theorem yield $\ell \in C^{2}(ℝ^{k})$ with $𝑸(\beta) = 𝔼[XX^{\prime}H(Z^{\prime}\beta)] \ge 0$ and continuous $𝑸(\cdot)$. If a maximizer $\beta _ {0} \in B$ on convex $B \subset ℝ^{k}$ satisfies $\nabla\ell(\beta _ {0})^{\prime}(\beta - \beta _ {0}) \le 0$ for all $\beta \in B$ (${0}$ when $\beta _ {0} \in \mathop{\mathrm{int}}\nolimits(B){}$) and $𝑸(\beta _ {0}) = 𝔼[XX^{\prime}H(Z^{\prime}\beta _ {0})] \gt 0$, Taylor expansion along $\beta _ {t} = \beta _ {0} + t(\beta - \beta _ {0})$ for $\beta \ne \beta _ {0}$ gives $\ell(\beta _ {t}) \le \ell(\beta _ {0}) - \frac{t^{2}}{2}(\beta - \beta _ {0})^{\prime}𝑸(\tilde{\beta} _ {t})(\beta - \beta _ {0}) \lt \ell(\beta _ {0})$ for small $t \in (0, 1)$, and concavity $\ell(\beta _ {t}) \ge (1 - t)\ell(\beta _ {0}) + t\ell(\beta)$ forces $\ell(\beta) \lt \ell(\beta _ {0})$, proving global uniqueness of $\beta _ {0}$.

**Note.** The concavity argument via the negative population Hessian $𝑸(\beta) = 𝔼[X X' H(Z'\beta)]$ immediately follows the opening claim. Section 25.6 Pseudo-True Values. Source passage: Ch_25/Ch_25.md, lines 281-281, 289-295, 327-327; proof lines 282-288; manuscript p. 817-818.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L1769-L1815). Also: [`result_25_6_concavity_expected_log_likelihood_strict`](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L521-L535), [`result_25_6_concavity_expected_log_likelihood`](../../../lean/Hansen_METRICS/Ch25/BinaryChoice.lean#L500-L519)
