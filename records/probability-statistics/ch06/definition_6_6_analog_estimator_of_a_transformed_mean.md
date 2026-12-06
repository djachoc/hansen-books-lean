[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Definition (6.6 analog estimator of a transformed mean)

**Depends on:** Definition (6.4 analog principle), Definition 6.7

**Statement.**
Many parameters can be written as the expectation of a transformation of $X$. For example, the second moment is $\mu _ {2}^{\prime}=𝔼\left[X^{2}\right]$. In general, we can write this class of parameters as

$$
    \theta=𝔼[g(X)]
$$

for some function $g(x)$. The parameter is finite if $𝔼\vert g(X)\vert\lt\infty$. The random variable $Y=g(X)$ is a transformation of the random variable $X$. The parameter $\theta$ is the expectation of $Y$.

The analog estimator of $\theta$ is the sample mean of $g\left(X _ {i}\right)$. This is

$$
    \widehat{\theta}=\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}\right) .
$$

It is the same as the sample mean of $Y _ {i}=g\left(X _ {i}\right)$.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ and a Borel-measurable function $g : D \to ℝ^{q}$ defined on a Borel set $D \subseteq ℝ^{m}$ with $ℙ(X \in D) = 1$ (for instance, $D = (0, \infty)$ when $g(x) = \log x$), so that $g(X _ {i})$ is almost surely well-defined for all $i = 1, \dots, n$, together with $𝔼\Vert g(X)\Vert \lt \infty$ for the target parameter $\theta = 𝔼[g(X)] = \int _ {D}g(x)\thinspace d\mu _ {F}(x)$ to exist and be finite (Bass (2024, Proposition 21.3); Davidson (1994, Theorem 9.6); `Definition (11.2 transformed sample mean)`).

**Note.** Section 6.6 Expected Value of Transformations. Source passage: Ch_06/Ch_06.md, lines 137-151; manuscript p. 133.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
