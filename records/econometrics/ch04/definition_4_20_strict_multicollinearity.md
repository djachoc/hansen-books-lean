[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.20 strict multicollinearity)

**Depends on:** none

**Statement.**
As discussed in Section 3.24, if $𝑿^{\prime} 𝑿$ is singular then $\left(𝑿^{\prime} 𝑿\right)^{-1}$ and $\widehat{\beta}$ are not defined. This situation is called **strict multicollinearity** as the columns of $𝑿$ are linearly dependent, i.e., there is some ${\alpha \neq 0}$ such that $𝑿 \alpha=0$. Most commonly this arises when sets of regressors are included which are identically related. In Section 3.24 we discussed possible causes of strict multicollinearity and discussed the related problem of ill-conditioning which can cause numerical inaccuracies in severe cases.

**Note (addendum).** Mathematical completion: For $𝑿 \in ℝ^{n \times k}$, $\ker(𝑿'𝑿) = \ker(𝑿)$ (`Definition (A.6 matrix rank nonsingularity and inverse)`), so $𝑿'𝑿$ is singular if and only if $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$ (which holds automatically whenever $n \lt k$). When $\mathop{\mathrm{rank}}\nolimits(𝑿) = r \lt k$, the normal equations $𝑿'𝑿b = 𝑿'𝒀$ remain consistent (`Theorem 3.2` requires full column rank only for uniqueness) and the set of least squares minimizers is the $(k - r)$-dimensional affine subspace $𝑿^{+}𝒀 + \ker(𝑿)$; linear contrasts $c'\beta$ with $c \in \mathop{\mathrm{row}}\nolimits(𝑿) = \ker(𝑿)^{\perp}$ remain uniquely estimable via $c'𝑿^{+}𝒀$ ($\widehat{𝒀} = 𝑿𝑿^{+}𝒀$ is unique), whereas coordinates $\beta _ {j}$ with $𝒆 _ {j} \notin \mathop{\mathrm{row}}\nolimits(𝑿)$ are non-identified (Zyskind (1967, Section 1)).

**Note.** Section 4.20 Multicollinearity. Source passage: Ch_04/Ch_04.md, lines 1293-1293; manuscript p. 123.

**Note (references).** (1) Zyskind, G. (1967). "On canonical forms, non-negative covariance matrices and best and simple least squares linear estimators in linear models." The Annals of Mathematical Statistics, 38(4), 1092–1109. · [DOI 10.1214/aoms/1177698779](https://doi.org/10.1214/aoms/1177698779)
