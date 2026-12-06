[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Result (6.9 bias under nonlinear transformations)

**Depends on:** Definition 6.8, Definition 6.9, Theorem 2.9

**Regime.** An unbiased estimator transformed by a concave or convex function.

**Delivers.** A sign bound for the bias of the transformed estimator.

**Statement.**
Nonlinear transformations generally do not preserve unbiasedness. If $h(\theta)$ is nonlinear then $\widehat{\beta}=$ $h(\widehat{\theta})$ is generally not unbiased for $\beta=h(\theta)$. In certain cases we can infer the direction of bias.

**Proof.**
Jensen's inequality (Theorem 2.9) states that if $h(u)$ is concave then

$$
    𝔼[\widehat{\beta}]=𝔼[h(\widehat{\theta})] \leq h(𝔼[\widehat{\theta}])=h(\theta)=\beta
$$

so $\widehat{\beta}$ is biased downwards. Similarly if $h(u)$ is convex then

$$
    𝔼[\widehat{\beta}]=𝔼[h(\widehat{\theta})] \geq h(𝔼[\widehat{\theta}])=h(\theta)=\beta
$$

so $\widehat{\beta}$ is biased upwards.

**Note (addendum).** Mathematical completion: Applying Theorem 2.9 (Jensen's inequality; Bass (2024, Proposition 21.6), Davidson (1994, Theorem 9.12), and companion `hansen_2022_econometrics :: Result (Jensen's Inequality B.27)`) requires a convex interval $I \subseteq ℝ$ such that $ℙ(\widehat{\theta} \in I) = 1$, $h : I \to ℝ$ is convex or concave on $I$, $𝔼\vert\widehat{\theta}\vert \lt \infty$ with $𝔼[\widehat{\theta}] = \theta \in I$, and $𝔼\vert h(\widehat{\theta})\vert \lt \infty$ so $\mathop{\mathrm{bias}}\nolimits[h(\widehat{\theta})]$ is finite (without $𝔼\vert h(\widehat{\theta})\vert \lt \infty$, $\widehat{\theta} = X _ {1} \sim t _ {2}$ is unbiased for $\theta = 0$ with $𝔼\vert\widehat{\theta}\vert \lt \infty$ by `Result (3.14 Student t moments)`, yet for convex $h(u) = u^{2}$ we have $𝔼[h(\widehat{\theta})] = \infty$). Moreover, when $h$ is strictly convex on $I$, $𝔼\vert h(\widehat{\theta})\vert \lt \infty$, and $\theta$ lies in the interior $I^{\circ}$ (or $ℙ(\widehat{\theta} = \theta) \lt 1$ on $I$), choosing a supporting subgradient $c \in [h _ {-}^{\prime}(\theta), h _ {+}^{\prime}(\theta)]$ via Davidson (1994, Lemma 9.13) gives $h(u) - h(\theta) - c(u - \theta) \gt 0$ for every $u \in I \setminus \lbrace\theta\rbrace$, so taking expectations proves strict upward bias $𝔼[h(\widehat{\theta})] \gt h(\theta)$ (resp. strict downward bias $𝔼[h(\widehat{\theta})] \lt h(\theta)$ for strictly concave $h$) if and only if $\widehat{\theta}$ is non-degenerate ($ℙ(\widehat{\theta} = \theta) \lt 1$).

**Note.** The remainder of the paragraph applies Jensen’s inequality first to a concave transformation and then to a convex one. Section 6.9 Estimation Bias. Source passage: Ch_06/Ch_06.md, lines 324-324; proof lines 325-337; manuscript p. 136.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L132-L145). Also: [`result_6_9_bias_nonlinear_transformations_strict`](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L777-L810)
