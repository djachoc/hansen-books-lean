[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Definition (17.6 kernel variance estimators and standard errors)

**Depends on:** Definition (17.3 kernel density estimator)

**Statement.**
The expressions (17.6) and (17.7) can be used to motivate estimators of the variance $V _ {\widehat{f}}$. An estimator based on the finite sample formula (17.6) is the scaled sample variance of the kernel smooths $h^{-1} K\left(\frac{X _ {i}-x}{h}\right)$

$$
    \widehat{V} _ {\widehat{f}}(x)=\frac{1}{n-1}\left(\frac{1}{n h^{2}} \sum _ {i=1}^{n} K\left(\frac{X _ {i}-x}{h}\right)^{2}-\widehat{f}(x)^{2}\right) .
$$

An estimator based on the asymptotic formula (17.7) is

$$
    \widehat{V} _ {\widehat{f}}(x)=\frac{\widehat{f}(x) R _ {K}}{n h} . \qquad (17.9)
$$

Using either estimator, a standard error for $\widehat{f}(x)$ is $\widehat{V} _ {\widehat{f}}(x)^{1 / 2}$.

**Referenced equations:**

$$
    V _ {\widehat{f}}=\mathop{\mathrm{var}}\nolimits[\widehat{f}(x)]=\frac{1}{n h^{2}} \mathop{\mathrm{var}}\nolimits\left[K\left(\frac{X-x}{h}\right)\right] . \qquad (17.6)
$$

$$
    V _ {\widehat{f}}=\frac{f(x) R _ {K}}{n h}+o\left(\frac{1}{n h}\right) \qquad (17.7)
$$

**Note (addendum).** Mathematical completion: The sample-variance estimator requires $n \ge 2$ and $h \gt 0$, and equals $\frac{1}{n(n-1)}\sum _ {i=1}^n (Z _ i - \bar{Z})^2$ with $Z _ i := h^{-1}K((X _ i - x)/h)$ and $\bar{Z} = \widehat{f}(x)$ (`Result (6.13 decomposition of the sample variance)`; cf. `hansen_2022_econometrics :: Definition (19.16 variance estimators and standard errors for kernel regression)`). This sum-of-squares identity proves two key properties for inference: first, $\frac{1}{nh^2}\sum _ {i=1}^n K((X _ i - x)/h)^2 - \widehat{f}(x)^2 \ge 0$ holds deterministically by Cauchy–Schwarz so the square root $\widehat{V} _ {\widehat{f}}(x)^{1/2}$ is always real and nonnegative; second, for i.i.d. observations, $𝔼[\widehat{V} _ {\widehat{f}}(x)] = \frac{1}{n}\mathop{\mathrm{var}}\nolimits[Z _ 1] = V _ {\widehat{f}}$ (`Theorem 6.8`) is exactly unbiased in finite samples. Under `Definition 17.1`, if $f$ is continuous at $x$ with $f(x) \gt 0$, $h \to 0$, and $nh \to \infty$ (plus bounded kernel support, $\Vert f\Vert _ \infty \lt \infty$, or $\lim _ {\vert u\vert\to\infty}\vert u\vert K(u) = 0$), both variance estimators are ratio-consistent for $V _ {\widehat{f}}$: for (17.9), $nh \widehat{V} _ {\widehat{f}}(x) = \widehat{f}(x)R _ K \xrightarrow{p} f(x)R _ K$ by `Theorem 17.6`; for the sample-variance estimator, $W _ n := \frac{1}{nh}\sum _ {i=1}^n K((X _ i - x)/h)^2$ has $𝔼[W _ n] = f(x)R _ K + o(1)$ and $\mathop{\mathrm{var}}\nolimits[W _ n] \le \frac{\bar{K}^2}{nh}𝔼[h^{-1}K((X - x)/h)^2] = O((nh)^{-1}) \to 0$, so `Theorem 7.2` gives $W _ n \xrightarrow{p} f(x)R _ K$ and $nh\widehat{V} _ {\widehat{f}}(x) = \frac{n}{n-1}(W _ n - h\widehat{f}(x)^2) \xrightarrow{p} f(x)R _ K$. Note that for compactly supported kernels, both estimators equal ${0}$ whenever no observation falls inside the smoothing window around $x$.

**Note.** Theorem 17.2 defines the variance being estimated and its kernel roughness constant. Section 17.6 Variance Estimation and Standard Errors. Source passage: Ch_17/Ch_17.md, lines 232-244; manuscript p. 343.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
