[Econometrics: records](../README.md) / [`ch27`](README.md)

### Definition (27.3 inverse Mills ratio)

**Depends on:** none

**Statement.**
The function $\lambda(x)=\phi(x) / \Phi(x)$ in (27.3) is called the **inverse Mills ratio**.

**Referenced equations:**

$$
    \begin{aligned}
    m^{{\char"23}}(X) & =𝔼\left[Y^{{\char"23}} \mid X\right]=X^{\prime} \beta+\sigma \lambda\left(\frac{X^{\prime} \beta}{\sigma}\right) . \qquad (27.3)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Since $\phi(x) = (2\pi)^{-1/2}\exp(-x^{2}/2) \gt 0$ and $\Phi(x) = \int _ {-\infty}^{x}\phi(u)\thinspace du \in (0, 1)$ for all $x \in ℝ$ (`hansen_2022_probabilitystatistics :: Definition (5.2 standard normal distribution function)`), the inverse Mills ratio $\lambda = \phi/\Phi : ℝ \to (0, \infty)$ is everywhere strictly positive and $C^{\infty}$ (`hansen_2022_probabilitystatistics :: Definition 5.3`). Using $\Phi'(x) = \phi(x)$ and $\phi'(x) = -x\phi(x)$, the quotient rule gives $\lambda'(x) = \frac{-x\phi(x)\Phi(x) - \phi(x)^{2}}{\Phi(x)^{2}} = -\lambda(x)(x + \lambda(x))$, i.e., $\lambda'(x) + \lambda(x)^{2} = -x\lambda(x)$. To establish the sharp derivative bounds (`hansen_2022_probabilitystatistics :: Theorem 5.7`), let $U _ {x}$ have the lower-truncated standard normal density $p _ {x}(u) = \frac{\phi(u)}{\Phi(x)}\mathbb{1}\lbrace u \gt -x\rbrace$ (using $1 - \Phi(-x) = \Phi(x)$ from `hansen_2022_probabilitystatistics :: Result (5.2 standard normal symmetry)`); integrating $\phi'(u) = -u\phi(u)$ and $(-u\phi(u))' = (u^{2} - 1)\phi(u)$ on $(-x, \infty)$ yields $𝔼[U _ {x}] = \frac{\phi(-x)}{\Phi(x)} = \lambda(x)$ and $𝔼[U _ {x}^{2}] = \frac{\Phi(x) - x\phi(x)}{\Phi(x)} = 1 - x\lambda(x)$, so $\mathop{\mathrm{var}}\nolimits[U _ {x}] = 1 - x\lambda(x) - \lambda(x)^{2} = 1 + \lambda'(x)$. Because $U _ {x} \gt -x$ a.s. and $p _ {x}$ is nondegenerate, $\lambda(x) = 𝔼[U _ {x}] \gt -x$ (so $x + \lambda(x) \gt 0$ and $\lambda'(x) \lt 0$) and $\mathop{\mathrm{var}}\nolimits[U _ {x}] \gt 0$, proving $0 \lt \lambda(x)(x + \lambda(x)) \lt 1$ and $-1 \lt \lambda'(x) \lt 0$ for all $x \in ℝ$ (under the upper-tail convention $\tilde{\lambda}(c) := \phi(c)/(1 - \Phi(c)) = \lambda(-c)$, this reads $\tilde{\lambda}'(c) = \tilde{\lambda}(c)(\tilde{\lambda}(c) - c)$ with $0 \lt \tilde{\lambda}(c)(\tilde{\lambda}(c) - c) \lt 1$). Furthermore, $\lim _ {x \to +\infty}\lambda(x) = 0$, $\lambda(x) = -x - x^{-1} + O(\vert x\vert^{-3}) \to +\infty$ as $x \to -\infty$, and $\lambda''(x) \gt 0$ on $ℝ$ (Sampford (1953)), making $\lambda : ℝ \to (0, \infty)$ a strictly decreasing, strictly convex $C^{\infty}$ diffeomorphism.

**Note.** Here $\phi(x)$ and $\Phi(x)$ denote the standard normal density and distribution functions. Section 27.3 Censored Regression Functions. Source passage: Ch_27/Ch_27.md, lines 86-86; manuscript p. 856.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Sampford, M. R. (1953): “Some inequalities on Mill’s ratio and related functions,” *The Annals of Mathematical Statistics*, 24, 130-132. · [DOI 10.1214/aoms/1177729093](https://doi.org/10.1214/aoms/1177729093)
