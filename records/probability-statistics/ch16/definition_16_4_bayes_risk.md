[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Definition (16.4 Bayes Risk)

**Depends on:** Definition (16.3 posterior density)

**Statement.**
One way to justify this choice of estimator is as follows. Let $\ell(T, \theta)$ denote the loss associated by using the estimator $T=T(X)$ when $\theta$ is the truth. You can think of this as the cost (lost profit, lost utility) induced by using $T$ instead of $\theta$. The **Bayes Risk** of an estimator $T$ is the expected loss calculated using the posterior density $\pi(\theta \mid X)$. This is

$$
    R(T \mid X)=\int _ {\Theta} \ell(T, \theta) \pi(\theta \mid X) d \theta.
$$

This is the average loss weighted by the posterior.

Given a loss function $\ell(T, \theta)$ the optimal Bayes estimator is the one which minimizes the Bayes Risk. In principle this means that a user can tailor a specialized estimator for a situation where a loss function is well-specified by the economic problem. In practice, however, it is can be difficult to find the estimator $T$ which minimizes the Bayes Risk outside a few well-known loss functions.

**Note (addendum).** Mathematical completion: In statistical decision theory (Lehmann and Casella (1998, Chapter 4)), $R(T \mid x) = \int _ {\Theta} \ell(T(x), \theta)\pi(\theta \mid x)\thinspace d\nu _ {\Theta}(\theta)$ is the posterior expected loss (conditional Bayes risk) at realization $X = x$, whereas the integrated Bayes risk of a measurable estimator $T : 𝒳^{n} \to 𝒟$ is $r(\pi, T) := \int _ {\Theta} R _ {\theta}(T)\pi(\theta)\thinspace d\nu _ {\Theta}(\theta)$ with frequentist risk $R _ {\theta}(T) = \int _ {𝒳^{n}} \ell(T(x), \theta)L _ {n}(x \mid \theta)\thinspace d\mu^{\otimes n}(x)$. To reduce integrated Bayes risk minimization to pointwise minimization of $R(d \mid x)$ for each $x$, assume $(𝒳^{n}, 𝒜^{\otimes n}, \mu^{\otimes n})$ and $(\Theta, ℬ _ {\Theta}, \nu _ {\Theta})$ are $\sigma$-finite, $(d, \theta) \mapsto \ell(d, \theta) \in [0, \infty]$ is $ℬ _ {𝒟} \otimes ℬ _ {\Theta}$-measurable and nonnegative (or $(x, \theta) \mapsto \ell(T(x), \theta)L _ {n}(x \mid \theta)\pi(\theta)$ is jointly integrable; note Fubini's theorem can fail without integrability or joint measurability as in Bass (2024, Example 11.4) and Bass (2024, Example 11.5)), and $T$ is $(𝒜^{\otimes n}, ℬ _ {𝒟})$-measurable. Then $(x, \theta) \mapsto \ell(T(x), \theta)L _ {n}(x \mid \theta)\pi(\theta) \ge 0$ is $𝒜^{\otimes n} \otimes ℬ _ {\Theta}$-measurable, so the Fubini-Tonelli theorem (Bass (2024, Theorem 11.3)) swaps the prior and sample integrals: $r(\pi, T) = \int _ {𝒳^{n}} (\int _ {\Theta} \ell(T(x), \theta)L _ {n}(x \mid \theta)\pi(\theta)\thinspace d\nu _ {\Theta}(\theta))\thinspace d\mu^{\otimes n}(x) = \int _ {\lbrace0 \lt m \lt \infty\rbrace} R(T(x) \mid x)m(x)\thinspace d\mu^{\otimes n}(x) = 𝔼[R(T(X) \mid X)]$ (valid even for improper $\sigma$-finite priors, provided $m(x) \lt \infty$ for $\mu^{\otimes n}$-almost every $x$). Consequently, if a measurable rule $T^{\ast}(x)$ satisfies $R(T^{\ast}(x) \mid x) = \inf _ {d \in 𝒟} R(d \mid x)$ for $P _ {X}$-almost every $x$, monotonicity of integration yields $r(\pi, T^{\ast}) \le r(\pi, T)$ for every measurable estimator $T$. Note also that taking local ${0}\text{-}{1}$ ball loss $\ell _ {\varepsilon}(d, \theta) = \mathbb{1}\lbrace\Vert d - \theta\Vert \gt \varepsilon\rbrace$ on $ℝ^{k}$ gives $\varepsilon^{-k}(1 - R _ {\varepsilon}(d \mid x)) \to V _ {k}\pi(d \mid x)$ as ${\varepsilon \downarrow 0}$ ($V _ {k}$ the unit-ball volume) when $\pi(\cdot \mid x)$ is continuous, motivating the maximum a posteriori (MAP) mode $\mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} \pi(\theta \mid x)$.

**Note.** Section 16.4 Bayesian Estimation. Source passage: Ch_16/Ch_16.md, lines 95-103; manuscript p. 318-319.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Lehmann, Erich L. and George Casella (1998): *Theory of Point Estimation*, Second Edition, Springer. · [DOI 10.1007/b98854](https://doi.org/10.1007/b98854)
