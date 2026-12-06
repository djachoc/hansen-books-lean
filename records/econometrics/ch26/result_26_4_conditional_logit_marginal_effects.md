[Econometrics: records](../README.md) / [`ch26`](README.md)

### Result (26.4 conditional logit marginal effects)

**Depends on:** Definition (26.4 conditional logit model), Result (26.4 conditional logit response probabilities), Exercise 26.5

**Regime.** Conditional logit response probabilities (26.8) differentiable in alternative-specific regressors x_j and x_ell; deterministic calculus identity.

**Delivers.** Own marginal effect delta\_{jj}(w,x) = gamma P_j(w,x)(1 - P_j(w,x)), cross marginal effect delta\_{j ell}(w,x) = -gamma P_j(w,x) P_ell(w,x) for j != ell, and cross-effect symmetry delta\_{j ell}(w,x) = delta\_{ell j}(w,x).

**Statement.**
For the inputs $X _ {j}$ we calculate ${ }^{6}$ that

$$
    \delta _ {j j}(w, x)=\frac{\partial}{\partial x _ {j}} P _ {j}(w, x)=\gamma P _ {j}(w, x)\left(1-P _ {j}(w, x)\right) \qquad (26.9)
$$

and for $j \neq \ell$

$$
    \delta _ {j \ell}(w, x)=\frac{\partial}{\partial x _ {\ell}} P _ {j}(w, x)=-\gamma P _ {j}(w, x) P _ {\ell}(w, x) . \qquad (26.10)
$$

Note that these are double indexed ( $j$ and $\ell$ ). For example for $X=$ cost, $j=$ train and $\ell=$ air, $\delta _ {j \ell}$ is the marginal effect of a change in the cost of air travel on the probability of train travel. In the conditional logit model, calculation (26.10) implies the symmetric response $\delta _ {j \ell}(w, x)=\delta _ {\ell j}(w, x)$. This means that the marginal effect of (for example) air cost on train travel equals the marginal effect of train cost on air travel ${ }^{7}$.

**Referenced equations:**

$$
    P _ {j}(w, x)=\frac{\exp \left(w^{\prime} \beta _ {j}+x _ {j}^{\prime} \gamma\right)}{\sum _ {\ell=1}^{J} \exp \left(w^{\prime} \beta _ {\ell}+x _ {\ell}^{\prime} \gamma\right)} . \qquad (26.8)
$$

**Proof.** Not proved in source. Footnote 6 says: "See Exercise 26.5."

**Note (addendum).** Mathematical completion (omitted proof of (26.9)–(26.10), elasticities, and Footnote 7): Write $D(w, x) := \sum _ {m=1}^{J}\exp(w'\beta _ {m} + x _ {m}'\gamma) \gt 0$, treating $x _ {1}, \dots, x _ {J} \in ℝ^{k _ {X}}$ as functionally independent continuous vectors; for each $\ell \in \lbrace1, \dots, J\rbrace$, $\frac{\partial}{\partial x _ {\ell}}D(w, x) = \exp(w'\beta _ {\ell} + x _ {\ell}'\gamma)\gamma = D(w, x)P _ {\ell}(w, x)\gamma$. When $\ell = j$, differentiating $P _ {j}(w, x) = \exp(w'\beta _ {j} + x _ {j}'\gamma)/D(w, x)$ by the quotient rule gives $\delta _ {jj}(w, x) = \frac{\exp(w'\beta _ {j} + x _ {j}'\gamma)\gamma}{D(w, x)} - \frac{\exp(w'\beta _ {j} + x _ {j}'\gamma)D(w, x)P _ {j}(w, x)\gamma}{D(w, x)^{2}} = \gamma P _ {j}(w, x)(1 - P _ {j}(w, x))$, proving (26.9). When $\ell \ne j$, $\exp(w'\beta _ {j} + x _ {j}'\gamma)$ is constant with respect to $x _ {\ell}$, so $\delta _ {j\ell}(w, x) = -\frac{\exp(w'\beta _ {j} + x _ {j}'\gamma)}{D(w, x)^{2}}D(w, x)P _ {\ell}(w, x)\gamma = -\gamma P _ {j}(w, x)P _ {\ell}(w, x) = \delta _ {\ell j}(w, x)$, proving (26.10) and probability conservation $\sum _ {j=1}^{J}\delta _ {j\ell}(w, x) = \gamma P _ {\ell}(1 - P _ {\ell}) - \gamma P _ {\ell}\sum _ {j \ne \ell} P _ {j} = 0$. The implied own-elasticity is $\frac{\partial\log P _ {j}(w, x)}{\partial\log x _ {j,m}} = \gamma _ {m}x _ {j,m}(1 - P _ {j}(w, x))$ and the cross-elasticity for $j \ne \ell$ is $\frac{\partial\log P _ {j}(w, x)}{\partial\log x _ {\ell,m}} = -\gamma _ {m}x _ {\ell,m}P _ {\ell}(w, x)$, which is identical across *every* $j \ne \ell$ (a direct consequence of IIA forcing proportional substitution). If instead $x _ {\ell}$ enters via a nonlinear $C^{1}$ transformation $h(x _ {\ell})'\gamma$ (Footnote 7), the chain rule gives $\frac{\partial P _ {j}}{\partial x _ {\ell}} = -\bigl(\frac{\partial h(x _ {\ell})'}{\partial x _ {\ell}}\gamma\bigr)P _ {j}P _ {\ell}$, breaking symmetry $\delta _ {j\ell} = \delta _ {\ell j}$ whenever $\frac{\partial h(x _ {\ell})'}{\partial x _ {\ell}}\gamma \ne \frac{\partial h(x _ {j})'}{\partial x _ {j}}\gamma$ (e.g., $h(u) = \log u$ when $x _ {\ell} \ne x _ {j}$).

**Note.** Footnote 6 defers the calculation to Exercise 26.5, which is marked UNVERIFIED (an exercise posed without a solution). Footnote 7 notes that cross-effect symmetry breaks down if nonlinear transformations of the regressors are included. Section 26.4 Conditional Logit. Source passage: Ch_26/Ch_26.md, lines 179-191; manuscript p. 834.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/ChoiceCalculus.lean#L71-L107)
