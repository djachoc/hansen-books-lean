[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.12 annihilator matrix)

**Depends on:** Definition (3.11 projection and hat matrix)

**Statement.**
Define

$$
    𝑴=𝑰 _ {n}-𝑷=𝑰 _ {n}-𝑿\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime}
$$

where $𝑰 _ {n}$ is the $n \times n$ identity matrix.
Note that

$$
    𝑴 𝑿=\left(𝑰 _ {n}-𝑷\right) 𝑿=𝑿-𝑷 𝑿=𝑿-𝑿=0 . \qquad (3.21)
$$

Thus $𝑴$ and $𝑿$ are orthogonal.
We call $𝑴$ the **annihilator matrix** due to the property that for any matrix $𝒁$ in the range space of $𝑿$ then

$$
    𝑴 𝒁=𝒁-𝑷 𝒁=0 .
$$

For example, $𝑴 𝑿 _ {1}=0$ for any subcomponent $𝑿 _ {1}$ of $𝑿$, and $𝑴 𝑷=0$ (see Exercise 3.7).

**Note (addendum).** Mathematical completion: Well-posedness of $𝑴 = 𝑰 _ {n} - 𝑿(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime} \in ℝ^{n \times n}$ requires $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (extending to arbitrary rank via $𝑴 = 𝑰 _ {n} - 𝑿𝑿^{-}$). Moreover, $𝑴$ annihilates $𝒁 \in ℝ^{n \times m}$ ($𝑴𝒁 = 𝟎 _ {n \times m}$) **if and only if** $\mathop{\mathrm{col}}\nolimits(𝒁) \subseteq \mathop{\mathrm{col}}\nolimits(𝑿)$ (since $𝑴𝒁 = 𝟎 \iff 𝒁 = 𝑷𝒁$ by `Result (3.11 projection fixes the regressor space)`), and in particular $𝑴𝑷 = (𝑰 _ {n} - 𝑷)𝑷 = 𝑷 - 𝑷^{2} = 𝟎 _ {n \times n} = 𝑷𝑴$.

**Note.** Section 3.12 Annihilator Matrix. Source passage: Ch_03/Ch_03.md, lines 615-635; manuscript p. 74-75.
