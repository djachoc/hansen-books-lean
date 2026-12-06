[Econometrics: records](../README.md) / [`ch26`](README.md)

### Result (26.4 conditional logit response probabilities)

**Depends on:** Definition (26.4 conditional logit model), Theorem 26.1

**Regime.** Conditional logit latent utility U_j^* = W'beta_j + X_j'gamma + varepsilon_j with i.i.d. Type I extreme value errors; no moment condition; inherited: Definition (26.4 conditional logit model), Theorem 26.1.

**Delivers.** Closed-form conditional logit response probabilities P_j(w, x) = exp(w'beta_j + x_j'gamma) / sum\_{ell=1}^J exp(w'beta_ell + x_ell'gamma).

**Statement.**
From Theorem 26.1 we deduce that the probability response functions equal

$$
    P _ {j}(w, x)=\frac{\exp \left(w^{\prime} \beta _ {j}+x _ {j}^{\prime} \gamma\right)}{\sum _ {\ell=1}^{J} \exp \left(w^{\prime} \beta _ {\ell}+x _ {\ell}^{\prime} \gamma\right)} . \qquad (26.8)
$$

**Referenced equations:**

$$
    U _ {j}^{\ast}=X _ {j}^{\prime} \gamma+\varepsilon _ {j} . \qquad (26.6)
$$

$$
    U _ {j}^{\ast}=W^{\prime} \beta _ {j}+X _ {j}^{\prime} \gamma+\varepsilon _ {j} . \qquad (26.7)
$$

**Proof.**
This is multinomial logit but with regressors and coefficients $W^{\prime} \beta _ {j}+X _ {j}^{\prime} \gamma$.

**Note (addendum).** Mathematical completion: Assume $(\varepsilon _ {1}, \dots, \varepsilon _ {J})$ is conditionally independent of $(W, X)$ with conditional i.i.d. Type I extreme value distribution (`Definition 26.1`), or more generally conditional GEV distribution (26.3) with ${0 \lt \tau \le 1}$ (Footnote 5; omitting conditional independence $\varepsilon \perp (W, X)$—for instance when an unobserved product attribute in $\varepsilon _ {j}$ correlates with price in $X _ {j}$, as in Section 26.12—invalidates (26.8)). Conditional on $(W, X) = (w, x)$, set $V _ {j} := w'\beta _ {j} + x _ {j}'\gamma$; because the proof of `Theorem 26.1` depends on $X'\beta _ {j}$ solely through the deterministic utility differences $\mu _ {j\ell} = V _ {j} - V _ {\ell} = w'(\beta _ {j} - \beta _ {\ell}) + (x _ {j} - x _ {\ell})'\gamma$, `Theorem 26.1` applies verbatim with $V _ {j}$ in place of $X'\beta _ {j}$ to give $P _ {j}(w, x) = \frac{\exp((w'\beta _ {j} + x _ {j}'\gamma)/\tau)}{\sum _ {\ell=1}^{J}\exp((w'\beta _ {\ell} + x _ {\ell}'\gamma)/\tau)}$, which equals (26.8) at $\tau = 1$ (and for ${0 \lt \tau \lt 1}$ is observationally indistinguishable from $\tau = 1$ with rescaled parameters $(\beta _ {j}/\tau, \gamma/\tau){}$).

**Note.** Section 26.4 states the reduction to Theorem 26.1 (with tau = 1 and deterministic utility part W'beta_j + X_j'gamma) in the sentence immediately after (26.8); Exercise 26.4 asks the reader to write out the verification. Section 26.4 Conditional Logit. Source passage: Ch_26/Ch_26.md, lines 160-164; proof lines 166-166; manuscript p. 834.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/GeneralizedExtremeValue.lean#L486-L506). Also: [`result_26_4_conditional_logit_response_probabilities`](../../../lean/Hansen_METRICS/Ch26/GeneralizedExtremeValue.lean#L441-L484)
