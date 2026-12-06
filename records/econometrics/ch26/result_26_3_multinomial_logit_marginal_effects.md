[Econometrics: records](../README.md) / [`ch26`](README.md)

### Result (26.3 multinomial logit marginal effects)

**Depends on:** Definition (26.3 simple multinomial logit), Exercise 26.3

**Regime.** Simple multinomial logit response probabilities (26.2) differentiable in continuous regressor vector x; deterministic calculus identity.

**Delivers.** Analytical derivative delta_j(x) = (partial / partial x) P_j(x) = P_j(x)(beta_j - sum\_{ell=1}^J beta_ell P_ell(x)).

**Statement.**
The coefficients of a multinomial choice model can be difficult to interpret. Therefore in applications it may be useful to examine and report marginal effects. We can calculate ${ }^{2}$ that the marginal effects are

$$
    \delta _ {j}(x)=\frac{\partial}{\partial x} P _ {j}(x)=P _ {j}(x)\left(\beta _ {j}-\sum _ {\ell=1}^{J} \beta _ {\ell} P _ {\ell}(x)\right) . \qquad (26.4)
$$

**Referenced equations:**

$$
    P _ {j}(x)=\frac{\exp \left(x^{\prime} \beta _ {j}\right)}{\sum _ {\ell=1}^{J} \exp \left(x^{\prime} \beta _ {\ell}\right)} . \qquad (26.2)
$$

**Proof.** Not proved in source. Footnote 2 says: "See Exercise 26.3."

**Note (addendum).** Mathematical completion (omitted proof of (26.4) and sign-ambiguity analysis): Let $D(x) := \sum _ {\ell=1}^{J} \exp(x'\beta _ {\ell}) \gt 0$, so $\frac{\partial}{\partial x}\exp(x'\beta _ {j}) = \exp(x'\beta _ {j})\beta _ {j}$ and $\frac{\partial}{\partial x}D(x) = \sum _ {\ell=1}^{J}\exp(x'\beta _ {\ell})\beta _ {\ell}$. Applying the quotient rule to $P _ {j}(x) = \exp(x'\beta _ {j})/D(x)$ yields $\delta _ {j}(x) = \frac{\partial}{\partial x}P _ {j}(x) = \frac{\exp(x'\beta _ {j})\beta _ {j}}{D(x)} - \frac{\exp(x'\beta _ {j})}{D(x)^{2}}\sum _ {\ell=1}^{J}\exp(x'\beta _ {\ell})\beta _ {\ell} = P _ {j}(x)\bigl(\beta _ {j} - \sum _ {\ell=1}^{J}\beta _ {\ell}P _ {\ell}(x)\bigr)$, which is invariant to shifting all $\beta _ {\ell}$ by a constant vector (hence invariant to the base normalization $\beta _ {J} = 0$), satisfies $\sum _ {j=1}^{J}\delta _ {j}(x) = \bar{\beta}(x) - \bigl(\sum _ {j=1}^{J} P _ {j}(x)\bigr)\bar{\beta}(x) = 0$ where $\bar{\beta}(x) := \sum _ {\ell=1}^{J} P _ {\ell}(x)\beta _ {\ell}$, and implies elasticities $\frac{\partial\log P _ {j}(x)}{\partial\log x _ {m}} = x _ {m}(\beta _ {j,m} - \bar{\beta} _ {m}(x))$. Crucially, unlike binary logit (`Definition (25.3 binary choice index model)`), when $J \ge 3$ the $m$-th component $[\delta _ {j}(x)] _ {m} = P _ {j}(x)(\beta _ {j,m} - \bar{\beta} _ {m}(x))$ need *not* have the same sign as $\beta _ {j,m}$ even under $\beta _ {J} = 0$: for $J = 3$, scalar $x$, $\beta _ {3} = 0$, $\beta _ {1} = 1 \gt 0$, and $\beta _ {2} = 4 \gt 0$, at $x = 0$ we have $P _ {1}(0) = P _ {2}(0) = P _ {3}(0) = 1/3$ and $\bar{\beta}(0) = 5/3$, so $\delta _ {1}(0) = \frac{1}{3}(1 - \frac{5}{3}) = -\frac{2}{9} \lt 0$ despite $\beta _ {1} \gt 0$ (for binary or discrete components of $X$, finite differences $P _ {j}(x^{(1)}) - P _ {j}(x^{(0)})$ replace derivatives).

**Note.** Footnote 2 defers the derivation to Exercise 26.3, which is marked UNVERIFIED (an exercise posed without a solution). Section 26.3 Multinomial Logit. Source passage: Ch_26/Ch_26.md, lines 111-115; manuscript p. 832.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/ChoiceCalculus.lean#L58-L69)
