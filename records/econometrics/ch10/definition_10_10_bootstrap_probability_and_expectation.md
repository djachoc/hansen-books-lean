[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.10 bootstrap probability and expectation)

**Depends on:** Definition (10.9 bootstrap distribution)

**Statement.**
Let $Y^{\ast}$ be a random draw from the sample $\left\lbrace Y _ {1}, \ldots, Y _ {n}\right\rbrace$. What is the distribution of $Y^{\ast}$ ?

Since we are fixing the observations, the correct question is: What is the conditional distribution of $Y^{\ast}$, conditional on the observed data? The empirical distribution function $F _ {n}$ summarizes the information in the sample, so equivalently we are talking about the distribution conditional on $F _ {n}$. Consequently we will write the bootstrap probability function and expectation as

$$
    \begin{aligned}
    ℙ^{\ast}\left[Y^{\ast} \leq x\right] & =ℙ\left[Y^{\ast} \leq x \mid F _ {n}\right] \cr
    𝔼^{\ast}\left[Y^{\ast}\right] & =𝔼\left[Y^{\ast} \mid F _ {n}\right] .
    \end{aligned}
$$

Notationally, the starred distribution and expectation are conditional given the data.

The (conditional) distribution of $Y^{\ast}$ is the empirical distribution function $F _ {n}$, which is a discrete distribution with mass points ${1} / n$ on each observation $Y _ {i}$. Thus even if the original data come from a continuous distribution, the bootstrap data distribution is discrete.

**Note (addendum).** Mathematical completion: On the canonical product space $(\Omega \times \Omega^\ast, ℱ \otimes ℱ^\ast, ℙ \otimes ℙ^\ast)$ where $\Omega^\ast = (\lbrace1, \dots, n\rbrace^n)^{ℕ}$ carries the independent uniform resampling indices, Fubini–Tonelli guarantees that for every $ℱ \otimes ℱ^\ast$-measurable $g(Y _ 1^\ast, \dots, Y _ n^\ast)$ (not depending on $b \gt 1$), $𝔼^\ast[g(Y _ 1^\ast, \dots, Y _ n^\ast)] (\omega) = n^{-n}\sum _ {i _ 1=1}^n \dots \sum _ {i _ n=1}^n g(Y _ {i _ 1}(\omega), \dots, Y _ {i _ n}(\omega))$ is finite for every $\omega \in \Omega$ whenever $g$ takes finite values on $(ℝ^m)^n$, is $\sigma(𝒳 _ n)$-measurable, and coincides $ℙ$-almost surely with the measure-theoretic conditional expectation $𝔼 _ {ℙ \otimes ℙ^\ast}[g(Y _ 1^\ast, \dots, Y _ n^\ast) \mid \sigma(𝒳 _ n)]$; crucially, however, if a random variable $W(\omega, \omega^\ast)$ also depends on $\text{non-}\sigma(𝒳 _ n)$-measurable randomness on $\Omega$ (such as a future observation or asymptotic limit $Z$), then $ℙ^\ast(\cdot)$ must be interpreted strictly as regular conditional probability given $\sigma(𝒳 _ n)$.

**Note.** Section 10.10 The Distribution of the Bootstrap Observations. Source passage: Ch_10/Ch_10.md, lines 447-460; manuscript p. 269.
