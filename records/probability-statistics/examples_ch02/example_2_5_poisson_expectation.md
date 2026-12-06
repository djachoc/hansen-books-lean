[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.5 Poisson expectation)

**Depends on:** Definition 2.5

**Statement.**
**Example**: $ℙ[X=k]=\frac{e^{-1}}{k!}$ for non-negative integer $k$.

$$
    𝔼[X]=\sum _ {k=0}^{\infty} k \frac{e^{-1}}{k!}=0+\sum _ {k=1}^{\infty} k \frac{e^{-1}}{k!}=\sum _ {k=1}^{\infty} \frac{e^{-1}}{(k-1)!}=\sum _ {k=0}^{\infty} \frac{e^{-1}}{k!}=1 .
$$

**Note (addendum).** Mathematical completion: Because every support value $k \ge 0$ is nonnegative, absolute convergence in Definition 2.5 holds automatically once the series converges; dropping the $k = 0$ term and re-indexing $m = k - 1 \ge 0$ via Definition A.10 ($\sum _ {m=0}^{\infty}1/m! = e$) yields $𝔼[X] = e^{-1}\sum _ {m=0}^{\infty}1/m! = 1$ (`Result (3.6 Poisson moments)` at $\lambda = 1$).

**Note.** Section 2.5 Expectation. Source passage: Ch_02/Ch_02.md, lines 120-124; manuscript p. 25.
