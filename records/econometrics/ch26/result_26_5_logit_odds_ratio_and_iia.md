[Econometrics: records](../README.md) / [`ch26`](README.md)

### Result (26.5 logit odds ratio and IIA)

**Depends on:** Definition (26.4 conditional logit model), Result (26.4 conditional logit response probabilities)

**Regime.** Conditional or multinomial logit response probabilities (26.8) for fixed parameters theta and regressors (W, X); deterministic algebraic identity.

**Delivers.** Odds ratio P_j(W,X&#124;theta) / P_ell(W,X&#124;theta) = exp(W'beta_j + X_j'gamma) / exp(W'beta_ell + X_ell'gamma), depending only on inputs of alternatives j and ell.

**Statement.**
The multinomial logit model has an undesirable restriction. For fixed parameters and regressors the ratio of the probability of two alternatives is

$$
    \frac{P _ {j}(W, X \mid \theta)}{P _ {\ell}(W, X \mid \theta)}=\frac{\exp \left(W^{\prime} \beta _ {j}+X _ {j}^{\prime} \gamma\right)}{\exp \left(W^{\prime} \beta _ {\ell}+X _ {\ell}^{\prime} \gamma\right)} . \qquad (26.11)
$$

This **odds ratio** is a function only of the inputs $X _ {j}$ and $X _ {\ell}$, does not depend on any of the inputs specific to the other alternatives, and is unaltered by the presence of other alternatives.

**Referenced equations:**

$$
    P _ {j}(w, x)=\frac{\exp \left(w^{\prime} \beta _ {j}+x _ {j}^{\prime} \gamma\right)}{\sum _ {\ell=1}^{J} \exp \left(w^{\prime} \beta _ {\ell}+x _ {\ell}^{\prime} \gamma\right)} . \qquad (26.8)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of (26.11) and subset choice invariance): Because $\exp(u) \gt 0$ for all $u \in ℝ$, both $D(W, X \mid \theta) := \sum _ {m=1}^{J}\exp(W'\beta _ {m} + X _ {m}'\gamma) \gt 0$ and $P _ {\ell}(W, X \mid \theta) = \exp(W'\beta _ {\ell} + X _ {\ell}'\gamma)/D(W, X \mid \theta) \gt 0$ hold for all $(W, X)$ and $\theta$. Dividing $P _ {j}(W, X \mid \theta) = \exp(W'\beta _ {j} + X _ {j}'\gamma)/D(W, X \mid \theta)$ by $P _ {\ell}(W, X \mid \theta)$ cancels the common normalizing denominator $D(W, X \mid \theta)$ identically, yielding (26.11), or equivalently $\frac{P _ {j}(W, X \mid \theta)}{P _ {\ell}(W, X \mid \theta)} = \exp\bigl(W'(\beta _ {j} - \beta _ {\ell}) + (X _ {j} - X _ {\ell})'\gamma\bigr)$. More generally, conditioning on selection within any subset of alternatives $S \subseteq \lbrace1, \dots, J\rbrace$ ($\vert S\vert \ge 2$) gives $ℙ[Y = j \mid Y \in S, W, X] = \frac{P _ {j}(W, X \mid \theta)}{\sum _ {m \in S} P _ {m}(W, X \mid \theta)} = \frac{\exp(W'\beta _ {j} + X _ {j}'\gamma)}{\sum _ {m \in S}\exp(W'\beta _ {m} + X _ {m}'\gamma)}$ for every $j \in S$, which is the exact conditional logit probability on choice set $S$ with the same parameter vector $\theta$.

**Note.** Exercise 26.8 asks the reader to verify (26.11). Section 26.5 Independence of Irrelevant Alternatives. Source passage: Ch_26/Ch_26.md, lines 239-245; manuscript p. 836.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch26/ChoiceCalculus.lean#L109-L122)
