[Econometrics: records](../README.md) / [`ch26`](README.md)

### Result (26.7 mixed logit error correlation across alternatives)

**Depends on:** Definition (26.7 mixed logit model and log-likelihood), Definition (26.5 independence of irrelevant alternatives)

**Regime.** Mixed logit latent utility U_j^* = W'beta_j + X_j'eta + varepsilon_j with finite mean gamma = E[eta] and covariance matrix var[eta], varepsilon_j i.i.d. Type I extreme value independent of eta given X.

**Delivers.** Composite utility errors V_j = X_j'(eta - gamma) + varepsilon_j are conditionally heteroskedastic and correlated across alternatives, partially breaking IIA.

**Statement.**
A useful feature of the mixed logit model is that the random coefficients induce correlation among the alternatives.

This non-zero correlation means that the IIA property is partially broken, giving the mixed logit model more flexibility than the conditional logit model to capture choice behavior.

**Proof.**
To see this, write $\gamma=𝔼[\eta]$ and $V _ {j}=X _ {j}^{\prime}(\eta-\gamma)+\varepsilon _ {j}$. Then the model can be written as

$$
    Y _ {j}^{\ast}=W^{\prime} \beta _ {j}+X _ {j}^{\prime} \gamma+V _ {j}
$$

which is the conventional random utility framework but with errors $V _ {j}$ instead of $\varepsilon _ {j}$. An important difference is that these errors are conditionally heteroskedastic and correlated across alternatives:

$$
    𝔼\left[V _ {j} V _ {\ell} \mid X _ {j}, X _ {\ell}\right]=X _ {j}^{\prime} \mathop{\mathrm{var}}\nolimits[\eta] X _ {\ell} .
$$

**Note (printed slip).** The composite-error latent utility display prints Y_j^* = W'beta_j + X_j'gamma + V_j; read U_j^* on the left-hand side.

**Note (addendum).** The second display prints E[V_j V_ell &#124; X_j, X_ell] = X_j' var[eta] X_ell without restricting j != ell or centering varepsilon_j. Because Type I extreme value errors have nonzero mean (Euler's constant) and variance pi^2 / 6, X_j' var[eta] X_ell is the conditional covariance cov(V_j, V_ell &#124; X_j, X_ell) for j != ell, while var(V_j &#124; X_j) = X_j' var[eta] X_j + pi^2 / 6.

**Note (addendum).** Mathematical completion: Assume $\eta \perp (W, X)$ with $𝔼\Vert\eta\Vert^{2} \lt \infty$ ($\gamma := 𝔼[\eta]$, $\Sigma _ {\eta} := \mathop{\mathrm{var}}\nolimits[\eta]$) and $(\varepsilon _ {1}, \dots, \varepsilon _ {J}) \perp (\eta, W, X)$ i.i.d. Type I extreme value. Centering $\tilde{\varepsilon} _ {j} := \varepsilon _ {j} - \gamma _ {\mathrm{Euler}}$ ($𝔼[\tilde{\varepsilon} _ {j}] = 0$, $\mathop{\mathrm{var}}\nolimits[\tilde{\varepsilon} _ {j}] = \pi^{2}/6$, which shifts every $U _ {j}^{\ast}$ by $-\gamma _ {\mathrm{Euler}}$ without changing $\mathop{\mathrm{argmax}}\nolimits _ {j} U _ {j}^{\ast}$) gives centered composite error $\widetilde{V} _ {j} := X _ {j}'(\eta - \gamma) + \tilde{\varepsilon} _ {j}$ satisfying $𝔼[\widetilde{V} _ {j} \mid W, X] = 0$, $\mathop{\mathrm{var}}\nolimits(\widetilde{V} _ {j} \mid W, X) = X _ {j}'\Sigma _ {\eta}X _ {j} + \frac{\pi^{2}}{6}$, and $𝔼[\widetilde{V} _ {j}\widetilde{V} _ {\ell} \mid W, X] = \mathop{\mathrm{cov}}\nolimits(V _ {j}, V _ {\ell} \mid W, X) = X _ {j}'\Sigma _ {\eta}X _ {\ell}$ for $j \ne \ell$. To see directly why IIA fails whenever $\eta$ is non-degenerate, differentiating (26.14) with respect to $x _ {k}$ ($k \notin \lbrace j, \ell\rbrace$) under the integral sign (justified by Dominated Convergence when $𝔼\Vert\eta\Vert \lt \infty$ since $\Vert\frac{\partial}{\partial x _ {k}}P _ {j}(w, x \mid \eta)\Vert = \Vert\eta P _ {j}(w, x \mid \eta)P _ {k}(w, x \mid \eta)\Vert \le \Vert\eta\Vert$) yields $\frac{\partial}{\partial x _ {k}}\log\frac{P _ {j}(w, x)}{P _ {\ell}(w, x)} = \frac{\int \eta P _ {\ell}(w, x \mid \eta)P _ {k}(w, x \mid \eta)\thinspace dF(\eta)}{P _ {\ell}(w, x)} - \frac{\int \eta P _ {j}(w, x \mid \eta)P _ {k}(w, x \mid \eta)\thinspace dF(\eta)}{P _ {j}(w, x)}$, which is non-zero in general: for $J = 3$, $w = 0$, $ℙ[\eta = 1] = ℙ[\eta = -1] = 1/2$, $x _ {1} = 1$, and $x _ {2} = 0$, the odds ratio $P _ {1}/P _ {2}$ equals ${1}$ when alternative ${3}$ is removed from the choice set and tends to $e$ as $x _ {3} \to -\infty$, yet equals $\frac{4 + e + e^{-1}}{2 + 2(e + e^{-1})} \lt 1$ at $x _ {3} = 1$.

**Note.** Section 26.7 rewrites the latent utility around gamma = E[eta] with composite error V_j = X_j'(eta - gamma) + varepsilon_j between the opening claim and the concluding sentence. Section 26.7 Mixed Logit. Source passage: Ch_26/Ch_26.md, lines 348-348, 361-361; proof lines 349-359; manuscript p. 840-841.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/MixedLogit.lean#L11-L46)
