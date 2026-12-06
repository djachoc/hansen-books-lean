[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.6 undefined St. Petersburg expectation)

**Depends on:** Definition 2.5, Example (2.6 St. Petersburg Paradox)

**Statement.**
The above example is a non-convergent case where the expectation is infinite. In some non-convergent cases the expectation is undefined. Suppose that we modify the payout of the St. Petersburg bet so that the support points are $2^{k}$ and $-2^{k}$ each with probability $\pi _ {k}=2^{-k-1}$. Then the expected value is

$$
    𝔼[X]=\sum _ {k=1}^{\infty} 2^{k} \pi _ {k}-\sum _ {k=1}^{\infty} 2^{k} \pi _ {k}=\sum _ {k=1}^{\infty} \frac{1}{2}-\sum _ {k=1}^{\infty} \frac{1}{2}=\infty-\infty .
$$

This series is not convergent but also neither $+\infty$ nor $-\infty$. (It is tempting but incorrect to guess that the two infinite sums cancel.) In this case we say that the expectation is **not defined** or **does not exist**.

**Note (addendum).** Mathematical completion: First verify unit total mass on $𝒳 = \lbrace\pm 2^{k} : k \ge 1\rbrace$: $\sum _ {k=1}^{\infty}(\pi(2^{k}) + \pi(-2^{k})) = \sum _ {k=1}^{\infty}(2^{-k-1} + 2^{-k-1}) = \sum _ {k=1}^{\infty}2^{-k} = 1$. In the positive/negative decomposition of Definition 2.23 (`MeasureTheory.lintegral` in Mathlib), $I _ {1} = 𝔼[X^{+}] = \sum _ {k=1}^{\infty}2^{k}2^{-k-1} = +\infty$ and $I _ {2} = -𝔼[X^{-}] = -\sum _ {k=1}^{\infty}2^{k}2^{-k-1} = -\infty$, so $𝔼[X]$ is undefined even though $X$ is symmetric about ${0}$ ($-X \stackrel{d}{=} X$) and symmetric partial sums vanish.

**Note.** Section 2.6 Finiteness of Expectations. Source passage: Ch_02/Ch_02.md, lines 194-198; manuscript p. 27-28.
