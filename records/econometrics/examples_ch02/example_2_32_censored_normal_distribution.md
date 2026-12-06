[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.32 censored normal distribution)

**Depends on:** Example (2.32 top-coded income), Definition 2.10

**Statement.**
A typical solution to the identification problem is to assume a parametric distribution. For example, let $ℱ$ be the set of normal distributions $Y \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$. It is possible to show that the parameters ( $\mu, \sigma^{2}$ ) are identified for all $F \in ℱ$. That is, if we know that the uncensored distribution is normal we can uniquely determine the parameters from the censored distribution.

**Note (addendum).** Mathematical completion (omitted proof of parametric identification for censored normals): Let $𝒮 = \lbrace\mathrm{N}(\mu, \sigma^{2}) : \mu \in ℝ,\thinspace \sigma \gt 0\rbrace$ with fixed finite top-coding threshold $\tau \in ℝ$. For every $u \lt \tau$, the observable censored CDF satisfies $F^{\ast}(u) = F(u) = \Phi\bigl(\frac{u - \mu}{\sigma}\bigr) \in (0, 1)$, where $\Phi : ℝ \to (0, 1)$ is the standard normal CDF; since $\Phi^{\prime}(z) = (2\pi)^{-1/2}e^{-z^{2}/2} \gt 0$ everywhere on $ℝ$, $\Phi$ is strictly increasing with smooth inverse $\Phi^{-1} : (0, 1) \to ℝ$. Choosing any two distinct points $u _ {1} \lt u _ {2} \lt \tau$ gives $\Phi^{-1}(F^{\ast}(u _ {1})) = (u _ {1} - \mu)/\sigma \lt (u _ {2} - \mu)/\sigma = \Phi^{-1}(F^{\ast}(u _ {2}))$, uniquely determining $\sigma = \frac{u _ {2} - u _ {1}}{\Phi^{-1}(F^{\ast}(u _ {2})) - \Phi^{-1}(F^{\ast}(u _ {1}))} \gt 0$, $\sigma^{2}$, and $\mu = u _ {1} - \sigma\Phi^{-1}(F^{\ast}(u _ {1}))$ as explicit functionals of $F^{\ast}$.

**Note.** Section 2.32 Identification. Source passage: Ch_02/Ch_02.md, lines 1890-1890; manuscript p. 56.
