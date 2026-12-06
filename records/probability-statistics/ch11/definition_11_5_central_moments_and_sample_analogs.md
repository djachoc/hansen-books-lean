[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Definition (11.5 central moments and sample analogs)

**Depends on:** Definition (11.3 sample raw moment), Definition (11.2 multivariate sample mean)

**Statement.**
The $m^{t h}$ central moment of $X$ (for $m \geq 2$ ) is

$$
    \mu _ {m}=𝔼\left[(X-𝔼[X])^{m}\right] .
$$

By the binomial theorem (Theorem 1.11) this can be written as

$$
    \begin{aligned}
    \mu _ {m} & =\sum _ {k=0}^{m}\binom{m}{k}(-1)^{m-k} \mu _ {k}^{\prime} \mu^{m-k} \cr
    & =(-1)^{m} \mu^{m}+m(-1)^{m-1} \mu^{m}+\sum _ {k=2}^{m}\binom{m}{k}(-1)^{m-k} \mu _ {k}^{\prime} \mu^{m-k} \cr
    & =(-1)^{m}(1-m) \mu^{m}+\sum _ {k=2}^{m-1}\binom{m}{k}(-1)^{m-k} \mu _ {k}^{\prime} \mu^{m-k}+\mu _ {m}^{\prime} .
    \end{aligned}
$$

This is a nonlinear function of the uncentered moments $k=1, \ldots, m$. The sample analog estimator is

$$
    \begin{aligned}
    \widehat{\mu} _ {m} & =\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\bar{X} _ {n}\right)^{m} \cr
    & =\sum _ {k=0}^{m}\binom{m}{k}(-1)^{m-k} \widehat{\mu} _ {k}^{\prime} \widehat{\mu}^{m-k} \cr
    & =(-1)^{m}(1-m) \bar{X} _ {n}^{m}+\sum _ {k=2}^{m-1}\binom{m}{k}(-1)^{m-k} \widehat{\mu} _ {k}^{\prime} \widehat{\mu}^{m-k}+\widehat{\mu} _ {m}^{\prime} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Existence of $\mu _ {m}$ and all raw moments $\mu _ {k}^{\prime} = 𝔼[X^{k}]$ ($0 \le k \le m$) in the binomial expansion (Theorem 1.11) requires $𝔼\vert X\vert^{m} \lt \infty$ (so $𝔼\vert X\vert^{k} \le 1 + 𝔼\vert X\vert^{m} \lt \infty$ by `Result (2.26 finiteness of lower moments)` justifies termwise expectation), using $\mu _ {0}^{\prime} = \widehat{\mu} _ {0}^{\prime} = 1$, $\mu _ {1}^{\prime} = \mu$, $\widehat{\mu} _ {1}^{\prime} = \widehat{\mu} = \bar{X} _ {n}$, the convention $0^{0} = 1$ when $\mu = 0$ or $\bar{X} _ {n} = 0$, and the empty-sum convention $\sum _ {k=2}^{1}(\cdot) = 0$ at $m = 2$. Note that $\widehat{\mu} _ {m}$ is strictly invariant to location shifts $X _ {i} \mapsto X _ {i} + c$ and consistent under $𝔼\vert X\vert^{m} \lt \infty$, though generally biased in finite samples (for example, $𝔼[\widehat{\mu} _ {2}] = \frac{n-1}{n}\mu _ {2}$ by Theorem 6.8).

**Note.** The text uses the binomial theorem (Theorem 1.11) to express the same population and sample moments in terms of uncentered moments. Section 11.5 Central Moments. Source passage: Ch_11/Ch_11.md, lines 314-338; manuscript p. 230.
