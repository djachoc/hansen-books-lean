[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.26 model averaging estimator and equal weighting)

**Depends on:** Definition 28.4

**Statement.**
Given a weight vector we define the **averaging estimator**

$$
    \widehat{\theta}(w)=\sum _ {m=1}^{M} w _ {m} \widehat{\theta} _ {m} . \qquad (28.29)
$$

One simple method is **equal weighting**. This is achieved by setting $w _ {m}=1 / M$ and results in the estimator

$$
    \widehat{\theta}^{\ast}=\frac{1}{M} \sum _ {m=1}^{M} \widehat{\theta} _ {m} .
$$

**Note (addendum).** Mathematical completion: Forming $\widehat{\theta}(w) = \sum _ {m=1}^{M}w _ {m}\widehat{\theta} _ {m}$ requires all $\widehat{\theta} _ {m}$ to take values in a common vector space $ℝ^{p}$ (either by padding excluded submodel coordinates with zeros in the encompassing $K$-parameter space or by mapping each model to a common focus vector/fitted vector). For deterministic $w \in 𝒮$ ($𝟏 _ {M}^{\prime}w = 1$) when $𝔼\Vert\widehat{\theta} _ {m}\Vert^{2} \lt \infty$, $\widehat{\theta}(w) - \theta = \sum _ {m=1}^{M}w _ {m}(\widehat{\theta} _ {m} - \theta)$ gives $\mathop{\mathrm{wmse}}\nolimits _ {𝑾}[\widehat{\theta}(w)] = w^{\prime}\boldsymbol{\Psi}w$ where $\Psi _ {m\ell} := 𝔼[(\widehat{\theta} _ {m} - \theta)^{\prime}𝑾(\widehat{\theta} _ {\ell} - \theta)] = \mathop{\mathrm{tr}}\nolimits(𝑾\mathop{\mathrm{cov}}\nolimits(\widehat{\theta} _ {m}, \widehat{\theta} _ {\ell})) + b _ {m}^{\prime}𝑾b _ {\ell}$ ($b _ {m} = 𝔼[\widehat{\theta} _ {m}] - \theta$, $\boldsymbol{\Psi} \ge 0$). Justifying the text's oracle claim in Section 28.26: since $e _ {M} \in 𝒮$ recovers the full-model estimator $\widehat{\theta} _ {M}$, $\min _ {w \in 𝒮}w^{\prime}\boldsymbol{\Psi}w \le \Psi _ {MM} = \mathop{\mathrm{wmse}}\nolimits _ {𝑾}[\widehat{\theta} _ {M}]$ holds always, and the inequality is *strict* ($\lt$) whenever $\exists m \lt M$ with $\Psi _ {mM} \lt \Psi _ {MM}$ (since $\frac{d}{dt}[(1 - t)^{2}\Psi _ {MM} + 2t(1 - t)\Psi _ {mM} + t^{2}\Psi _ {mm}]\big\vert _ {t=0^{+}} = 2(\Psi _ {mM} - \Psi _ {MM}) \lt 0$); in particular, if $\widehat{\theta} _ {M}$ is unbiased ($b _ {M} = 0$) and satisfies Hausman orthogonality $\mathop{\mathrm{cov}}\nolimits(\widehat{\theta} _ {M} - \widehat{\theta} _ {m}, \widehat{\theta} _ {m}) = 0$ (`Result (8.4 finite-sample Hausman Equality)`), then $\Psi _ {mM} = \mathop{\mathrm{tr}}\nolimits(𝑾\mathop{\mathrm{var}}\nolimits[\widehat{\theta} _ {m}]) \lt \mathop{\mathrm{tr}}\nolimits(𝑾\mathop{\mathrm{var}}\nolimits[\widehat{\theta} _ {M}]) = \Psi _ {MM}$ holds for *every* $\theta$ whenever submodel $m$ has strictly smaller weighted variance, regardless of the magnitude of $b _ {m}$.

**Note.** Defines the general model averaging estimator $\widehat{\theta}(w)=\sum _ {m=1}^M w _ m\widehat{\theta} _ m$ (28.29) across $M$ candidate models and the equal-weighting special case $w _ m=1/M$. Section 28.26 Model Averaging. Source passage: Ch_28/Ch_28.md, lines 1245-1249, 1260-1264; manuscript p. 905-906.
