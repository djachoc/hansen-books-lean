[Probability and Statistics: records](../README.md) / [`examples_ch11`](README.md)

### Example (11.6 tilted auxiliary density)

**Depends on:** none

**Statement.**
To illustrate, Figure 11.1(a) displays an example density $f(x)=(3 / 4)\left(1-x^{2}\right)$ on [-1, 1] with auxiliary density $f _ {\mu}(x)=f(x)(1+x)$. We can see how the auxiliary density is a tilted version of the original density $f(x)$.

Let $𝔼 _ {\mu}$ denote expectation with respect to the auxiliary density. Since $\int _ {𝒳} x f(x) d x=0$ and $\int _ {𝒳} x^{2} f(x) d x=$ $\sigma^{2}$, we find

$$
    𝔼 _ {\mu}[X]=\int _ {𝒳} x f _ {\mu}(x) d x=\int _ {𝒳} x f(x) d x+\int _ {𝒳} x^{2} f(x) d x \mu / \sigma^{2}=\mu .
$$

Thus the auxiliary density has expectation $\mu$. In Figure 11.1(a), the mean of the two densities are indicated by the arrows to the x-axis. In this example we can see how the auxiliary density has a larger expected value, since the density has been tilted to the right. You can also show that the auxiliary density has a finite variance.

*[Figure 11.1: image not reproduced; see manuscript p. 233.]*

(a) True and Auxiliary Densities

(b) Space of Distribution Functions

Figure 11.1: Best Unbiased Estimation

**Note (addendum).** Mathematical completion: For $f(x) = \frac{3}{4}(1 - x^{2})$ on $𝒳 = [-1, 1]$, we have $\int _ {-1}^{1}f(x)\thinspace dx = 1$, $𝔼[X] = 0$, and $\sigma^{2} = \int _ {-1}^{1}\frac{3}{4}x^{2}(1 - x^{2})\thinspace dx = \frac{1}{5}$, so the tilted family (11.2) is $f _ {\mu}(x) = f(x)(1 + 5\mu x)$. Nonnegativity $1 + 5\mu x \ge 0$ for all $x \in [-1, 1]$ holds for $\mu \in [-1/5, 1/5]$ (with open interior $B = (-1/5, 1/5)$ around $\mu _ {0} = 0$ ensuring strict positivity $1 + 5\mu x \gt 0$ on $(-1, 1)$ and constant support $[-1, 1]$), and the plotted curve $f _ {\mu}(x) = f(x)(1 + x)$ corresponds to the upper boundary value $\mu = \sigma^{2} = 1/5$. Because $𝒳 = [-1, 1]$ is bounded, every $f _ {\mu}$ has finite variance $\mathop{\mathrm{var}}\nolimits _ {\mu}[X] = \int _ {-1}^{1}x^{2}f(x)(1 + 5\mu x)\thinspace dx - \mu^{2} = \frac{1}{5} - \mu^{2} \lt \infty$ (since $x^{3}f(x)$ is odd on $[-1, 1]$).

**Note.** In Section 11.6 the support is denoted by script X, σ² is the variance under f, and the subscript μ identifies expectation under the tilted density. Section 11.6 Best Unbiased Estimation. Source passage: Ch_11/Ch_11.md, lines 448-456, 468-474; manuscript p. 232-233.
