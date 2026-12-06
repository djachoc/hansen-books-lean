[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.21 clustered OLS estimator)

**Depends on:** Definition (4.21 cluster indexing and notation)

**Statement.**
Using this notation we can write the sums over the observations using the double sum $\sum _ {g=1}^{G} \sum _ {i=1}^{n _ {g}}$. This is the sum across clusters of the sum across observations within each cluster. The OLS estimator can be written as

$$
    \begin{aligned}
    \widehat{\beta} & =\left(\sum _ {g=1}^{G} \mkern0mu \sum _ {i=1}^{n _ {g}} X _ {i g} X _ {i g}^{\prime}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu \sum _ {i=1}^{n _ {g}} X _ {i g} Y _ {i g}\right) \cr
    & =\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝑿 _ {g}\right)^{-1}\left(\sum _ {g=1}^{G} \mkern0mu 𝑿 _ {g}^{\prime} 𝒀 _ {g}\right)  \qquad (4.49)\cr
    & =\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right) .
    \end{aligned}
$$

The residuals are $\widehat{e} _ {i g}=Y _ {i g}-X _ {i g}^{\prime} \widehat{\beta}$ in individual level notation and $\widehat{𝒆} _ {g}=𝒀 _ {g}-𝑿 _ {g} \widehat{\beta}$ in cluster level notation.

**Note (addendum).** Mathematical completion: Well-posedness of (4.49) requires $n = \sum _ {g=1}^{G} n _ {g} \ge k \ge 1$ and full column rank of the *pooled* design matrix, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, equivalently $\sum _ {g=1}^{G}𝑿 _ {g}'𝑿 _ {g} = 𝑿'𝑿 \gt 𝟎$ (individual cluster matrices $𝑿 _ {g}'𝑿 _ {g} \ge 𝟎$ need **not** be invertible—for instance when $n _ {g} \lt k$ or when $𝑿 _ {g}$ contains cluster-invariant regressors such as $\mathit{Tracking} _ {g}$ in (4.46)).

**Note.** Section 4.21 Clustered Sampling. Source passage: Ch_04/Ch_04.md, lines 1388-1398; manuscript p. 125.
