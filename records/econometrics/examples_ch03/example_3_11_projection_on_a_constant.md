[Econometrics: records](../README.md) / [`examples_ch03`](README.md)

### Example (3.11 projection on a constant)

**Depends on:** Definition (3.11 projection and hat matrix), Definition (3.3 sample mean)

**Statement.**
A special example of a projection matrix occurs when $𝑿=𝟏 _ {n}$ is an $n$-vector of ones. Then

$$
    𝑷=𝟏 _ {n}\left(𝟏 _ {n}^{\prime} 𝟏 _ {n}\right)^{-1} 𝟏 _ {n}^{\prime}=\frac{1}{n} 𝟏 _ {n} 𝟏 _ {n}^{\prime} .
$$

Note that in this case

$$
    𝑷 𝒀=𝟏 _ {n}\left(𝟏 _ {n}^{\prime} 𝟏 _ {n}\right)^{-1} 𝟏 _ {n}^{\prime} 𝒀=𝟏 _ {n} \bar{Y}
$$

creates an $n$-vector whose elements are the sample mean $\bar{Y}$.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ so $𝟏 _ {n}^{\prime}𝟏 _ {n} = \sum _ {i=1}^{n} 1 = n \gt 0$ is invertible with $(𝟏 _ {n}^{\prime}𝟏 _ {n})^{-1} = n^{-1}$. Every entry of $𝑷 = n^{-1}𝟏 _ {n}𝟏 _ {n}^{\prime}$ equals ${1}/n$, giving complete-balance leverage $h _ {11} = \dots = h _ {nn} = 1/n$, $\mathop{\mathrm{rank}}\nolimits(𝑷) = \mathop{\mathrm{tr}}\nolimits(𝑷) = 1$, and $(𝑷𝒀) _ {i} = \sum _ {j=1}^{n} n^{-1}Y _ {j} = \bar{Y}$ for $1 \le i \le n$.

**Note.** Section 3.11 Projection Matrix. Source passage: Ch_03/Ch_03.md, lines 559-571; manuscript p. 73.
