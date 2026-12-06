[Probability and Statistics: records](../README.md) / [`examples_ch06`](README.md)

### Example (6.7 variance and standard deviation)

**Depends on:** Definition (6.7 functions of population moments)

**Statement.**
For example, the population variance of $X$ is

$$
    \sigma^{2}=𝔼\left[(X-𝔼[X])^{2}\right]=𝔼\left[X^{2}\right]-(𝔼[X])^{2} .
$$

This is a function of $𝔼[X]$ and $𝔼\left[X^{2}\right]$. In this example the function $g$ takes the form $g(x)=\left(x^{2}, x\right)$ and $h$ takes the form $h(a, b)=a-b^{2}$. The population standard deviation is

$$
    \sigma=\sqrt{\sigma^{2}}=\sqrt{𝔼\left[X^{2}\right]-(𝔼[X])^{2}} .
$$

In this case $h(a, b)=\left(a-b^{2}\right)^{1 / 2}$.

**Note (addendum).** Mathematical completion: Existence and finiteness of $\sigma^{2}$ and $\sigma$ require $𝔼[X^{2}] \lt \infty$, which implies $𝔼\vert X\vert \le (𝔼[X^{2}])^{1/2} \lt \infty$ (`Result (2.26 finiteness of lower moments)`; Davidson (1994, Theorem 9.23)). For the standard deviation, $h(a, b) = (a - b^{2})^{1/2}$ is real-valued only on the convex parabolic domain $D = \lbrace(a, b) \in ℝ^{2} : a - b^{2} \ge 0\rbrace$; both the population moment pair $(𝔼[X^{2}], 𝔼[X])$ and every realized sample moment pair $(\frac{1}{n}\sum _ {i=1}^{n}X _ {i}^{2}, \bar{X} _ {n})$ ($n \ge 1$) lie in $D$ because $𝔼[X^{2}] - (𝔼[X])^{2} = 𝔼[(X - 𝔼[X])^{2}] \ge 0$ (Theorem 2.6) and $\frac{1}{n}\sum _ {i=1}^{n}X _ {i}^{2} - \bar{X} _ {n}^{2} = \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2} \ge 0$.

**Note.** Section 6.7 Functions of Parameters. Source passage: Ch_06/Ch_06.md, lines 183-195; manuscript p. 133.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
