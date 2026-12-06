[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.30 potential outcomes with covariates)

**Depends on:** Definition (2.30 potential outcomes model)

**Statement.**
Suppose that the observables include a set of covariates $X$ in addition to the outcome $Y$ and treatment $D$. We extend the potential outcomes model (2.52) to include $X$ :

$$
    Y=h(D, X, U) . \qquad (2.54)
$$

**Referenced equations:**

$$
    Y=h(D, U) \qquad (2.52)
$$

**Note (addendum).** Mathematical completion: Assumes $h : \lbrace0, 1\rbrace \times ℝ^{k} \times ℝ^{\ell} \to ℝ$ is Borel-measurable so $Y(d) := h(d, X, U)$ ($d \in \lbrace0, 1\rbrace$) are random variables, and crucially assumes the covariates $X$ are *pre-treatment* (unaffected by $D$, i.e., potential covariates satisfy $X(1) = X(0) = X$; if $X = X(D)$ is a post-treatment variable affected by $D$, holding $X$ fixed in $h(1, X, U) - h(0, X, U)$ masks indirect causal channels and introduces post-treatment collider bias even under randomized $D$).

**Note.** Section 2.30 Causal Effects. Source passage: Ch_02/Ch_02.md, lines 1733-1737; manuscript p. 51.
