[Econometrics: records](../README.md) / [`ch29`](README.md)

### Definition (29.3 high-dimensional regression)

**Depends on:** Definition (29.2 high dimensionality)

**Statement.**
We are familiar with the linear regression model $Y=X^{\prime} \beta+e$ where $X$ and $\beta$ are $p \times 1$ vectors ${ }^{1}$. In conventional regression models we are accustomed to thinking of the number of variables $p$ as small relative to the sample size $n$. Traditional parametric asymptotic theory assumes that $p$ is fixed as $n \rightarrow \infty$ which is typically interpreted as implying that $p$ is much smaller than $n$. Nonparametric regression theory assumes that $p \rightarrow \infty$ but at a much slower rate than $n$. This is interpreted as $p$ being moderately large but still much smaller than $n$. **High-dimensional regression** is used to describe the context where $p$ is very large, including the case where $p$ is larger than $n$. It even includes the case where $p$ is exponentially larger than $n$.

**Note (addendum).** Mathematical completion: Formalize high-dimensional regression as a triangular array $(Y _ {i n}, X _ {i n}) _ {i=1}^{n}$ on a sequence of probability spaces with $X _ {in} \in ℝ^{p _ {n}}$ and $\beta = \beta _ {n} \in ℝ^{p _ {n}}$, where the dimension $p _ {n}$ may grow with $n$ up to $\log p _ {n} = o(n)$. When $p \gt n$, $\mathop{\mathrm{rank}}\nolimits(𝑿^{\prime}𝑿) = \mathop{\mathrm{rank}}\nolimits(𝑿) \le n \lt p$, so by the rank-nullity theorem $\dim\ker(𝑿) = p - \mathop{\mathrm{rank}}\nolimits(𝑿) \ge p - n \ge 1$; consequently, the unpenalized normal equations $𝑿^{\prime}𝑿b = 𝑿^{\prime}𝒀$ admit an affine solution subspace $b _ {0} + \ker(𝑿)$ of dimension at least $p - n$ rather than a unique least squares estimator.

**Note.** Footnote 1 notes that in this chapter the regressor dimension is denoted by $p$ rather than $k$, following the machine learning literature. Section 29.3 High Dimensional Regression. Source passage: Ch_29/Ch_29.md, lines 31-31; manuscript p. 923.
