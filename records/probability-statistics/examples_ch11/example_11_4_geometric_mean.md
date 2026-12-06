[Probability and Statistics: records](../README.md) / [`examples_ch11`](README.md)

### Example (11.4 geometric mean)

**Depends on:** Result (11.4 smooth function inference)

**Statement.**
**Example**: Geometric Mean. The geometric mean of a random variable $X$ is

$$
    \beta=\exp (𝔼[\log (X)]) .
$$

In this case $h(\theta)=\exp (\theta)$. The plug-in-estimator equals

$$
    \begin{aligned}
    & \widehat{\beta}=\exp (\widehat{\theta}) \cr
    & \widehat{\theta}=\frac{1}{n} \sum _ {i=1}^{n} \log \left(X _ {i}\right) .
    \end{aligned}
$$

Since $H=\exp (\theta)=\beta$ the asymptotic variance of $\widehat{\beta}$ is

$$
    \begin{aligned}
    V _ {\beta} & =\beta^{2} \sigma _ {\theta}^{2} \cr
    \sigma _ {\theta}^{2} & =𝔼[\log (X)-𝔼[\log (X)]]^{2} .
    \end{aligned}
$$

An estimator of the asymptotic variance is

$$
    \begin{aligned}
    \widehat{V} _ {\beta} & =\widehat{\beta}^{2} \widehat{\sigma} _ {\theta}^{2} \cr
    \widehat{\sigma} _ {\theta}^{2} & =\frac{1}{n-1} \sum _ {i=1}^{n}\left(\log \left(X _ {i}\right)-\widehat{\theta}\right)^{2} .
    \end{aligned}
$$

In our sample the estimated geometric mean of wages is $\widehat{\beta}=24.9$. It's standard error is $s(\widehat{\beta})=$ $\sqrt{n^{-1} \widehat{\beta}^{2} \widehat{\sigma} _ {\theta}^{2}}=24.9 \times 0.66 / \sqrt{529}=0.7$.

**Note (printed slip).** The asymptotic variance component is printed as σ²_θ = 𝔼[log(X) − 𝔼[log(X)]]², placing the square outside the expectation; read σ²_θ = 𝔼[(log(X) − 𝔼[log(X)])²].

**Note (addendum).** Mathematical completion: Well-posedness of $\beta = \exp(𝔼[\log X])$ and $\widehat{\beta}$ requires $ℙ[X \gt 0] = 1$ and $𝔼\vert\log X\vert \lt \infty$ (cf. `Definition (6.7 geometric mean)`); valid asymptotic normality $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} \mathrm{N}(0, \beta^{2}\sigma _ {\theta}^{2})$ and consistency $\widehat{V} _ {\beta} \xrightarrow{p} V _ {\beta}$ via `Result (11.4 smooth function inference)` require i.i.d. observations $X _ {1}, \dots, X _ {n} \gt 0$ almost surely with $𝔼[(\log X)^{2}] \lt \infty$ and $n \ge 2$ (note that $ℙ[X \gt 0] = 1$ and $𝔼[X^{2}] \lt \infty$ do not by themselves imply $𝔼[(\log X)^{2}] \lt \infty$ near ${0}$, as shown by density $f(x) \propto x^{-1}(-\log x)^{-3}\mathbb{1} _ {(0, 1/2)}(x){}$).

**Note.** Section 11.4 Smooth Functions. Source passage: Ch_11/Ch_11.md, lines 161-194; manuscript p. 227-228.
