[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.9 generalized linear regression covariance model)

**Depends on:** none

**Statement.**
Take the linear regression model in matrix format

$$
    𝒀=𝑿 \beta+𝒆 . \qquad (4.17)
$$

Consider a generalized situation where the observation errors are possibly correlated and/or heteroskedastic. Specifically, suppose that

$$
    \begin{gathered}
    𝔼[𝒆 \mid 𝑿]=0  \qquad (4.18)
    \end{gathered}
$$

$$
    \begin{gathered}
    \mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿]=\Sigma \sigma^{2} \qquad (4.19)
    \end{gathered}
$$

for some $n \times n$ matrix ${\Sigma\gt0}$, possibly a function of $𝑿$, and some scalar $\sigma^{2}$. This includes the independent sampling framework where $\Sigma$ is diagonal but allows for non-diagonal covariance matrices as well. As a scaled covariance matrix, $\Sigma$ is necessarily symmetric and positive semi-definite.

**Note (addendum).** Mathematical completion: Any conditional covariance matrix $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿]$ is automatically symmetric positive semidefinite ($\ge 𝟎$), while (4.19) **additionally requires strict positive definiteness** $\Sigma = \Sigma(𝑿) \gt 𝟎$ a.s. (`Matrix.PosDef`, along with $\sigma^{2} \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $n \ge k \ge 1$) so that $\Sigma^{-1} \gt 𝟎$ and $\Sigma^{-1/2} \gt 𝟎$ exist in `Theorem 4.5` and (4.22). Note that $\sigma^{2}$ and $\Sigma$ are not separately identified from $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma^{2}\Sigma$ without a scale normalization such as $\mathop{\mathrm{tr}}\nolimits(\Sigma) = n$ or $\Sigma _ {11} = 1$, because $(c\sigma^{2})(c^{-1}\Sigma) = \sigma^{2}\Sigma$ for every $c \gt 0$; however, both $\widetilde{\beta} _ {\mathrm{gls}} = (𝑿'\Sigma^{-1}𝑿)^{-1}𝑿'\Sigma^{-1}𝒀$ and the lower bound $\sigma^{2}(𝑿'\Sigma^{-1}𝑿)^{-1}$ are completely invariant to this scale factor.

**Note.** Section 4.9 Generalized Least Squares. Source passage: Ch_04/Ch_04.md, lines 472-492; manuscript p. 107.
