[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.3 moment estimator)

**Depends on:** Definition (3.2 dataset and sample), Definition (3.3 sample mean)

**Statement.**
Now suppose that we are interested in a set of population expectations of possibly nonlinear functions of a random vector $Y$, say $\mu=𝔼[h(Y)]$. For example, we may be interested in the first two moments of $Y, 𝔼[Y]$ and $𝔼\left[Y^{2}\right]$. In this case the natural estimator is the vector of sample means,

$$
    \widehat{\mu}=\frac{1}{n} \sum _ {i=1}^{n} h\left(Y _ {i}\right) .
$$

We call $\widehat{\mu}$ the **moment estimator** for $\mu$.

**Note (addendum).** Mathematical completion: Let $Y, Y _ {1}, \dots, Y _ {n} : (\Omega, ℱ, ℙ) \to ℝ^{d}$ be Borel measurable and let $h : ℝ^{d} \to ℝ^{m}$ be Borel measurable; then for $n \ge 1$, $\widehat{\mu} = n^{-1}\sum _ {i=1}^{n} h(Y _ {i}) : \Omega \to ℝ^{m}$ is Borel measurable without moment restrictions, while existence of the target parameter $\mu = 𝔼[h(Y)] \in ℝ^{m}$ requires $𝔼\Vert h(Y)\Vert _ {2} \lt \infty$ (equivalently $𝔼\vert h _ {j}(Y)\vert \lt \infty$ for each coordinate $j = 1, \dots, m$).

**Note.** Section 3.3 Moment Estimators. Source passage: Ch_03/Ch_03.md, lines 70-76; manuscript p. 63.
