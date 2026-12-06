[Econometrics: records](../README.md) / [`examples_ch03`](README.md)

### Example (3.12 demeaning by an annihilator)

**Depends on:** Definition (3.12 annihilator matrix), Example (3.11 projection on a constant), Definition (3.3 sample mean)

**Statement.**
As discussed in the previous section, a special example of a projection matrix occurs when $𝑿=𝟏 _ {n}$ is an $n$-vector of ones, so that $𝑷=𝟏 _ {n}\left(𝟏 _ {n}^{\prime} 𝟏 _ {n}\right)^{-1} 𝟏 _ {n}^{\prime}$. The associated annihilator matrix is

$$
    𝑴=𝑰 _ {n}-𝑷=𝑰 _ {n}-𝟏 _ {n}\left(𝟏 _ {n}^{\prime} 𝟏 _ {n}\right)^{-1} 𝟏 _ {n}^{\prime} .
$$

While $𝑷$ creates a vector of sample means, $𝑴$ creates demeaned values:

$$
    𝑴 𝒀=𝒀-𝟏 _ {n} \bar{Y} .
$$

For simplicity we will often write the right-hand-side as $𝒀-\bar{Y}$. The $i^{t h}$ element is $Y _ {i}-\bar{Y}$, the **demeaned** value of $Y _ {i}$.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$; the centering matrix $𝑴 = 𝑰 _ {n} - n^{-1}𝟏 _ {n}𝟏 _ {n}^{\prime}$ is symmetric and idempotent with $\mathop{\mathrm{rank}}\nolimits(𝑴) = \mathop{\mathrm{tr}}\nolimits(𝑴) = n - 1$ ($𝑴 = 𝟎$ at $n = 1$), $𝑴𝟏 _ {n} = 𝟎 _ {n}$, and for any $𝒀, 𝒁 \in ℝ^{n}$, $𝒀^{\prime}𝑴𝒁 = (𝑴𝒀)^{\prime}(𝑴𝒁) = \sum _ {i=1}^{n}(Y _ {i} - \bar{Y})(Z _ {i} - \bar{Z})$.

**Note.** Section 3.12 Annihilator Matrix. Source passage: Ch_03/Ch_03.md, lines 651-663; manuscript p. 75.
