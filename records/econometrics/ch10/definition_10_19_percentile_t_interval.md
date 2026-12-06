[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.19 percentile-t interval)

**Depends on:** Definition (10.19 bootstrap t-ratio)

**Statement.**
The percentile-t interval is formed using the distribution of $T^{\ast}$. This can be calculated via the bootstrap algorithm. On each bootstrap sample the estimator $\widehat{\theta}^{\ast}$ and its standard error $s\left(\widehat{\theta}^{\ast}\right)$ are calculated, and the t-ratio $T^{\ast}=\left(\widehat{\theta}^{\ast}-\widehat{\theta}\right) / s\left(\widehat{\theta}^{\ast}\right)$ calculated and stored. This is repeated $B$ times. The $\alpha^{th}$ quantile $q _ {\alpha}^{\ast}$ is estimated by the $\alpha^{th}$ empirical quantile (or any quantile estimator) from the $B$ bootstrap draws of $T^{\ast}$.

The bootstrap percentile-t confidence interval is defined as

$$
    C^{\mathrm{pt}}=\left[\widehat{\theta}-s(\widehat{\theta}) q _ {1-\alpha / 2}^{\ast}, \widehat{\theta}-s(\widehat{\theta}) q _ {\alpha / 2}^{\ast}\right] .
$$

**Note (addendum).** Mathematical completion: Pay close attention to the **reversed quantile reflection** in (10.30): starting from the approximate pivot statement $1 - \alpha \approx ℙ(q _ {\alpha/2}^\ast \le \frac{\widehat{\theta} - \theta}{s(\widehat{\theta})} \le q _ {1-\alpha/2}^\ast)$ (assuming $s(\widehat{\theta}) \gt 0$), multiplying by $s(\widehat{\theta}) \gt 0$ and solving for $\theta$ reverses the inequalities to $\widehat{\theta} - s(\widehat{\theta}) q _ {1-\alpha/2}^\ast \le \theta \le \widehat{\theta} - s(\widehat{\theta}) q _ {\alpha/2}^\ast$, so the *upper* quantile $q _ {1-\alpha/2}^\ast$ enters the *lower* endpoint and the *lower* quantile $q _ {\alpha/2}^\ast$ enters the *upper* endpoint (Hall (1992, Section 3.2)): if $T^\ast$ is positively skewed ($q _ {1-\alpha/2}^\ast \gt -q _ {\alpha/2}^\ast \gt 0$), $C^{\mathrm{pt}}$ extends further to the *left* of $\widehat{\theta}$ to compensate for upward skewness of $\widehat{\theta}$, whereas Efron's percentile interval $C^{\mathrm{pc}}$ extends further to the *right* (Hall (1988)). Unlike $C^{\mathrm{pc}}$, $C^{\mathrm{bc}}$, and $C^{\mathrm{bca}}$, $C^{\mathrm{pt}}$ is equivariant under positive affine transformations $\phi = a + c\theta$ ($c \gt 0$, when $s(a + c\widehat{\theta}) = c s(\widehat{\theta}){}$) but is *not* transformation-respecting under nonlinear monotone transformations $m(\theta)$.

**Note.** Section 10.19 Percentile-t Interval. Source passage: Ch_10/Ch_10.md, lines 1035-1041; manuscript p. 283.

**Note (references).** (1) Hall, Peter (1988): “Theoretical comparison of bootstrap confidence intervals,” *The Annals of Statistics*, 16, 927-953. · [DOI 10.1214/aos/1176350933](https://doi.org/10.1214/aos/1176350933) (2) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7)
