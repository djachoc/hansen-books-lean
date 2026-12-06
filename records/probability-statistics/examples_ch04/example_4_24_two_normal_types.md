[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.24 two normal types)

**Depends on:** Definition (4.24 hierarchical distribution)

**Statement.**
**Normal Mixtures**. The model is

$$
    \begin{aligned}
    & \quad X \mid T \sim\left\lbrace\begin{array}{l}
    \mathrm{N}\left(\mu _ {1}, \sigma _ {1}^{2}\right) \quad \text { if } \quad T=1 \cr
    \mathrm{\nobreakspace N}\left(\mu _ {2}, \sigma _ {2}^{2}\right) \quad \text { if } \quad T=2
    \end{array}\right. \cr
    & ℙ[T=1]=p \cr
    & ℙ[T=2]=1-p .
    \end{aligned}
$$

Normal mixtures are commonly used in economics to model contexts with multiple "latent types". The random variable $T$ determines the "type" from which the random variable $X$ is drawn. The marginal density of $X$ equals the mixture of normals density

$$
    f\left(x \mid p _ {1}, \mu _ {1}, \sigma _ {1}^{2}, \mu _ {2}, \sigma _ {2}^{2}\right)=p \phi _ {\sigma _ {1}}\left(x-\mu _ {1}\right)+(1-p) \phi _ {\sigma _ {2}}\left(x-\mu _ {2}\right) .
$$

**Note (printed slip).** The density arguments include p₁, while the model and both mixture weights use p.

**Note (addendum).** Mathematical completion: Complementing the $p _ {1}$ subscript slip, require $p \in [0, 1]$ and $\sigma _ {1} \gt 0, \sigma _ {2} \gt 0$ (`Definition (3.25 mixture of normals)`, where $\phi _ {\sigma}(u) = \frac{1}{\sigma\sqrt{2\pi}}\exp(-u^{2}/(2\sigma^{2})){}$). Because the latent type $T \in \lbrace1, 2\rbrace$ is discrete rather than continuous, the marginal density follows from the law of total probability (`Theorem 1.6`) applied to the CDF, $F _ {X}(x) = p\thinspace ℙ[X \le x \mid T = 1] + (1 - p)\thinspace ℙ[X \le x \mid T = 2] = p\int _ {-\infty}^{x}\phi _ {\sigma _ {1}}(u - \mu _ {1})\thinspace du + (1 - p)\int _ {-\infty}^{x}\phi _ {\sigma _ {2}}(u - \mu _ {2})\thinspace du$, differentiated with respect to $x$ via `Theorem A.20`.

**Note.** The subscripted phi denotes the normal density at the indicated standard deviation. The normal density notation is given in Section 3.12. Section 4.24 Hierarchical Distributions. Source passage: Ch_04/Ch_04.md, lines 1502-1519; manuscript p. 107.
