[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Theorem 7.8

**Depends on:** Theorem 7.6, Theorem 7.7

**Regime.** i.i.d. observations, integrable norm of the moment function, transformation continuous at its expectation.

**Delivers.** Consistency of the plug-in estimator for a continuous function of population moments.

**Statement.**
**Theorem 7.8** If $X _ {i}$ are i.i.d., $𝔼\Vert g(X)\Vert\lt\infty$, and $h(u)$ is continuous at $u=\theta=𝔼[g(X)]$. Then for $\widehat{\theta}=$ $\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}\right), \widehat{\beta}=h(\widehat{\theta}) \xrightarrow[p]{ } \beta=h(\theta)$ as $n \rightarrow \infty$.

**Proof.**
Consider the plug-in estimator $\widehat{\beta}=h(\widehat{\theta})$ of the parameter $\beta=h(\theta)$ when $h(\cdot)$ is continuous. Under the conditions of Theorem 7.6, $\widehat{\theta} \xrightarrow[p]{ } \theta$. Applying the CMT, $\widehat{\beta}=h(\widehat{\theta}) \xrightarrow[p]{ } h(\theta)=\beta$.

**Note (addendum).** Mathematical completion: Assume $(X _ {i}) _ {i \ge 1}$ are i.i.d. random elements in a measurable space $(𝒳, 𝒜)$ with generic copy $X \stackrel{d}{=} X _ {1}$, $g : 𝒳 \to ℝ^{m}$ ($m \ge 1$) is $(𝒜, ℬ(ℝ^{m}))$-measurable with $𝔼\Vert g(X)\Vert \lt \infty$, and $h : D \to ℝ^{\ell}$ (${\ell \ge 1}$, $D \subseteq ℝ^{m}$ Borel, extended Borel-measurably to $ℝ^{m}$ if $ℙ[\widehat{\theta} \notin D] \gt 0$ at finite $n$) is Borel-measurable and continuous at $\theta = 𝔼[g(X)] \in D$ (with $\theta \in \mathop{\mathrm{int}}\nolimits(D)$ unless $ℙ[\widehat{\theta} \in D] = 1$ for all $n$). Measurability of $g$ ensures $(g(X _ {i})) _ {i \ge 1}$ are i.i.d. in $ℝ^{m}$, so `Theorem 7.6` yields $\widehat{\theta} \xrightarrow{p} \theta$ and `Theorem 7.7` yields $\widehat{\beta} = h(\widehat{\theta}) \xrightarrow{p} h(\theta) = \beta$ (companion smooth-function plug-in theorem `hansen_2022_econometrics :: Definition (6.6 plug-in estimator)` and `hansen_2022_econometrics :: Theorem 6.9`, whose canonical application with matrix inversion is OLS consistency `hansen_2022_econometrics :: Theorem 7.1`; Davidson (1994, Example 18.11)).

**Note.** The paragraph immediately before the theorem applies the vector WLLN and then the CMT. Section 7.10 Continuous Mapping Theorem. Source passage: Ch_07/Ch_07.md, lines 312-312; proof lines 310-310; manuscript p. 157.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch07/ConvergenceAndWeakLaws.lean#L528-L544)
