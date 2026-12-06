[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.14

**Depends on:** Definition 10.12, Definition (10.4 expected log density)

**Regime.** Mis-specified parametric family, pseudo-true parameter selected by Kullback-Leibler divergence, no separate moment condition stated.

**Delivers.** The pseudo-true parameter maximizes the expected log density.

**Statement.**
**Theorem 10.14** Under mis-specification, the pseudo-true parameter satisfies $\theta _ {0}=\underset{\theta \in \Theta}{\mathop{\mathrm{argmax}}\nolimits} \ell(\theta)$.

**Proof.**
To further characterize the pseudo-true value, notice that we can write the KLIC divergence as

$$
    \begin{aligned}
    \mathop{\mathrm{KLIC}}\nolimits\left(f, f _ {\theta}\right) & =\int f(x) \log f(x) d x-\int f(x) \log f(x \mid \theta) d x \cr
    & =\int f(x) \log f(x) d x-\ell(\theta)
    \end{aligned}
$$

where

$$
    \ell(\theta)=\int f(x) \log f(x \mid \theta) d x=𝔼[\log f(X \mid \theta)] .
$$

Since $\int f(x) \log f(x) d x$ does not depend on $\theta, \theta _ {0}$ can be found by maximization of $\ell(\theta)$. Hence $\theta _ {0}=$ $\underset{\theta \in \Theta}{\mathop{\mathrm{argmax}}\nolimits} \ell(\theta)$. This property is shared by the true parameter value under correct specification.

**Note (addendum).** Mathematical completion: Splitting $\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta}) = \int _ {𝒳} f(x)\log f(x)\thinspace d\mu(x) - \ell(\theta)$ without $\infty - \infty$ indeterminacy and concluding $\mathop{\mathrm{argmin}}\nolimits _ {\theta \in \Theta}\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta}) = \mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta}\ell(\theta)$ requires finite entropy of the true distribution, $\int _ {𝒳} f(x)\vert\log f(x)\vert\thinspace d\mu(x) \lt \infty$, together with $𝔼[(\log f(X \mid \theta)) _ {+}] \lt \infty$ for all $\theta \in \Theta$ (for instance under assumption 2 of `Theorem 10.8`). Without $\int _ {𝒳} f\vert\log f\vert\thinspace d\mu \lt \infty$, the literal equivalence can fail: for the true density $f(x) = \frac{\log 2}{x(\log(x/2))^{2}}\mathbb{1} _ {(0,1)}(x)$ (which integrates to ${1}$ with $0 \lt 𝔼[X] \lt 1$ but has $\int _ {0}^{1} f(x)\log f(x)\thinspace dx = +\infty$) and the exponential model $f(x \mid \theta) = \theta e^{-\theta x}$ (${\theta \gt 0}$), $\mathop{\mathrm{KLIC}}\nolimits(f, f _ {\theta}) = +\infty$ for *every* ${\theta \gt 0}$ whereas $\ell(\theta) = \log\theta - \theta 𝔼[X]$ is finite, strictly concave, and uniquely maximized at $\theta _ {0} = 1/𝔼[X]$. Consequently, in econometric QMLE and M-estimation theory (e.g., `hansen_2022_econometrics :: Definition (25.6 expected log-likelihood and pseudo-true value)` and `hansen_2022_econometrics :: Definition (28.4 Kullback-Leibler information criterion and target T)`), one defines the pseudo-true parameter directly as $\mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta}\ell(\theta)$, avoiding any entropy condition on the unknown true distribution.

**Note.** The preceding integral decomposition removes the term that is constant in the parameter. Section 10.17 Approximating Models. Source passage: Ch_10/Ch_10.md, lines 1041-1041; proof lines 1024-1039; manuscript p. 215.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/KullbackLeibler.lean#L105-L162)
