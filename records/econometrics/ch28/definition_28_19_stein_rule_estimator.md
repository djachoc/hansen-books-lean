[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.19 Stein-Rule estimator)

**Depends on:** Definition (28.2 weighted mean-squared error)

**Statement.**
To construct the optimal shrinkage weight we need the unknown $\lambda$. An unbiased estimator is $\widehat{\lambda}=$ $\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}-K$ (see Exercise 28.7) implying the shrinkage weight

$$
    \widehat{w}=\frac{K}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}} . \qquad (28.24)
$$

Replacing $K$ with a free parameter $c$ (which we call the shrinkage coefficient) we obtain

$$
    \widetilde{\theta}=\left(1-\frac{c}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) \widehat{\theta} . \qquad (28.25)
$$

This is often called a **Stein-Rule** estimator.

**Note (addendum).** Mathematical completion: Requires $𝑽 \gt 0$ and $\widehat{\theta} \ne 0$ so $\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} \gt 0$; whenever $\widehat{\theta}$ has an absolutely continuous distribution on $ℝ^{K}$ (such as $\mathrm{N}(\theta, 𝑽)$ with $𝑽 \gt 0$), $ℙ[\widehat{\theta} = 0] = 0$, and setting $\widetilde{\theta} := 0$ at $\widehat{\theta} = 0$ defines a Borel-measurable estimator everywhere on $ℝ^{K}$ (`hansen_2022_probabilitystatistics :: Definition (15.3 Stein-Rule estimators)`). Note that unbiasedness $𝔼[\widehat{\lambda}] = \lambda$ for $\widehat{\lambda} = \widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} - K$ requires only $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, $𝔼[\widehat{\theta}] = \theta$, and $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}] = 𝑽 \gt 0$ (`Example (28.2 stylized exclusion-restriction selection)`), and substituting $\widehat{\lambda}$ into $w _ {0} = K/(K + \lambda)$ produces $\widehat{w} = K/(\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta}) \gt 1$ whenever $\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} \lt K$.

**Note.** Defines the plug-in shrinkage weight $\widehat{w}=K/(\widehat{\theta}'𝑽^{-1}\widehat{\theta})$ (28.24) and the general Stein-Rule shrinkage estimator $\widetilde{\theta}=(1-c/(\widehat{\theta}'𝑽^{-1}\widehat{\theta}))\widehat{\theta}$ (28.25) with shrinkage constant $c$. Section 28.19 Shrinkage Methods. Source passage: Ch_28/Ch_28.md, lines 990-1002; manuscript p. 896.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
