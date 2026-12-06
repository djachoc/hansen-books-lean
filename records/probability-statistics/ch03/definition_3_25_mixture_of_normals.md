[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.25 mixture of normals)

**Depends on:** Definition (3.12 standard normal and scaled density notation)

**Statement.**
A **Mixture of Normals** density function is

$$
    \begin{aligned}
    f\left(x \mid p _ {1}, \mu _ {1}, \sigma _ {1}^{2}, \ldots, p _ {M}, \mu _ {M}, \sigma _ {M}^{2}\right) & =\sum _ {m=1}^{M} p _ {m} \phi _ {\sigma _ {m}}\left(x-\mu _ {m}\right) \cr
    \sum _ {m=1}^{M} p _ {m} & =1 .
    \end{aligned}
$$

$M$ is the number of mixture components.

**Note (addendum).** Mathematical completion: Well-posedness as a probability density requires an integer $M \ge 1$, nonnegative mixture weights $p _ {m} \ge 0$ for all $m \in \lbrace1, \dots, M\rbrace$ alongside $\sum _ {m=1}^{M} p _ {m} = 1$, component means $\mu _ {m} \in ℝ$, and component variances $\sigma _ {m}^{2} \gt 0$ with $\sigma _ {m} = +\sqrt{\sigma _ {m}^{2}} \gt 0$: if negative weights are allowed under $\sum _ {m=1}^{M} p _ {m} = 1$ (for instance $M = 2$, $p _ {1} = 3$, $p _ {2} = -2$, $\mu _ {1} = \mu _ {2} = 0$, $\sigma _ {1} = 1$, $\sigma _ {2} = 1/2$), then $f(0) = \frac{3 - 4}{\sqrt{2\pi}} = -\frac{1}{\sqrt{2\pi}} \lt 0$ violates Theorem 2.3. Under $p _ {m} \ge 0$ and $\sum _ {m=1}^{M} p _ {m} = 1$, $X$ has CDF $F(x) = \sum _ {m=1}^{M} p _ {m}\Phi((x - \mu _ {m})/\sigma _ {m})$ and is realized hierarchically (`Definition (4.24 hierarchical distribution)`; Robert and Casella (2004, Definition (the hierarchical decomposition of a distribution))) by drawing a latent component index $S \in \lbrace1, \dots, M\rbrace$ with $ℙ[S = m] = p _ {m}$ and $X \mid (S = m) \sim \mathrm{N}(\mu _ {m}, \sigma _ {m}^{2})$, giving $𝔼[X] = \bar{\mu} := \sum _ {m=1}^{M} p _ {m}\mu _ {m}$, $\mathop{\mathrm{var}}\nolimits[X] = \sum _ {m=1}^{M} p _ {m}\sigma _ {m}^{2} + \sum _ {m=1}^{M} p _ {m}(\mu _ {m} - \bar{\mu})^{2}$ (Theorem 4.13 and Theorem 4.14), and $M _ {X}(t) = \sum _ {m=1}^{M} p _ {m}\exp(\mu _ {m}t + \frac{1}{2}\sigma _ {m}^{2}t^{2}) \lt \infty$ for all $t \in ℝ$.

**Note.** Section 3.25 Mixtures of Normals. Source passage: Ch_03/Ch_03.md, lines 628-637; manuscript p. 68.

**Note (references).** (1) Robert, C. P. and G. Casella (2004). "Monte Carlo Statistical Methods." 2nd ed. Springer Texts in Statistics. Springer, New York. · [DOI 10.1007/978-1-4757-4145-2](https://doi.org/10.1007/978-1-4757-4145-2) · ISBN 978-1-4419-1939-7 (softcover reprint of the hardcover 2nd edition)
