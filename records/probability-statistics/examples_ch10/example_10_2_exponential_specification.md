[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.2 exponential specification)

**Depends on:** Definition 10.2

**Statement.**
For example, suppose the true density is $f(x)=2 e^{-2 x}$. The exponential model $f(x \mid \lambda)=\lambda^{-1} \exp (-x / \lambda)$ is a correctly specific model with $\lambda _ {0}=1 / 2$. The gamma model is also correctly specified with $\beta _ {0}=1 / 2$ and $\alpha _ {0}=1$. The lognormal model, in contrast, is mis-specified as there are no parameters such that the lognormal density equals $f(x)=2 e^{-2 x}$.

**Note (printed slip).** For f(x) = 2e⁻²ˣ, the text prints β₀ = 1/2; under the book's gamma rate parameterization f(x ∣ α, β) = β^α Γ(α)⁻¹ x^(α−1) exp(−xβ) (Section 3.17 and Exercise 10.11), read β₀ = 2.

**Note (addendum).** Mathematical completion: Both densities are supported on $(0, \infty)$ (with $f(x) = 2e^{-2x}\mathbb{1}\lbrace x \gt 0\rbrace$). To prove rigorously that the log-normal family is mis-specified ($P _ {\mu,\sigma^{2}} \ne P _ {0}$ for all $(\mu, \sigma^{2}) \in ℝ \times (0, \infty){}$), observe that the log-normal density $g _ {\mu,\sigma^{2}}(x) = (x\sigma\sqrt{2\pi})^{-1}\exp(-(\log x - \mu)^{2}/(2\sigma^{2}))$ on $(0, \infty)$ satisfies $\lim _ {x \downarrow 0} g _ {\mu,\sigma^{2}}(x) = 0$, whereas $\lim _ {x \downarrow 0} 2e^{-2x} = 2$; by continuity on $(0, \infty)$, $\lbrace x \gt 0 : g _ {\mu,\sigma^{2}}(x) \lt 1 \lt 2e^{-2x}\rbrace$ contains a non-empty open interval $(0, \delta)$ of positive Lebesgue measure, so $g _ {\mu,\sigma^{2}} \ne f$ in $L^{1}$.

**Note.** Section 10.2 Parametric Model. Source passage: Ch_10/Ch_10.md, lines 33-33; manuscript p. 193.
