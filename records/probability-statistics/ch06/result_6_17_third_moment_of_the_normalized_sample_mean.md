[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Result (6.17 third moment of the normalized sample mean)

**Depends on:** Definition (6.17 normalized sample mean), Definition 6.1

**Regime.** i.i.d. observations centered at zero, using the third central moment.

**Delivers.** Exact third moment of the normalized sample mean.

**Statement.**
Thus

$$
    𝔼\left[Z _ {n}^{3}\right]=\frac{\mu _ {3}}{n^{1 / 2}} . \qquad (6.2)
$$

This shows that the third moment of the normalized sample mean $Z _ {n}$ is a scale of the third central moment of the observations. If $X$ is skewed, then $Z _ {n}$ will skew in the same direction.

**Proof.**
To calculate higher moments, for simplicity and without loss of generality assume $\mu=0$. The third moment of $Z _ {n}$ is

$$
    𝔼\left[Z _ {n}^{3}\right]=\frac{1}{n^{3 / 2}} \sum _ {i=1}^{n} \sum _ {j=1}^{n} \sum _ {k=1}^{n} 𝔼\left[X _ {i} X _ {j} X _ {k}\right] .
$$

Note that

$$
    𝔼\left[X _ {i} X _ {j} X _ {k}\right]=\left\lbrace\begin{array}{cc}
    𝔼\left[X _ {i}^{3}\right]=\mu _ {3} & \text { if } i=j=k,(n \text { instances }) \cr
    0 & \text { otherwise } .
    \end{array}\right.
$$

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ and i.i.d. observations with sharp moment threshold $𝔼\vert X\vert^{3} \lt \infty$. For general $\mu = 𝔼[X] \in ℝ$, define $Y _ {i} = X _ {i} - \mu$; by `Result (6.2 transformations of an i.i.d. sample)`, $Y _ {1}, \dots, Y _ {n}$ are i.i.d. with $𝔼[Y _ {i}] = 0$, $𝔼\vert Y _ {i}\vert^{3} \lt \infty$, $𝔼[Y _ {i}^{3}] = \mu _ {3}$, and $Z _ {n} = n^{-1/2}\sum _ {i=1}^{n}Y _ {i}$ (justifying the reduction to $\mu = 0$), while $\vert Y _ {i}Y _ {j}Y _ {k}\vert \le \frac{1}{3}(\vert Y _ {i}\vert^{3} + \vert Y _ {j}\vert^{3} + \vert Y _ {k}\vert^{3}) \in L^{1}(ℙ)$. Partitioning all $n^{3}$ triples $(i, j, k) \in \lbrace1, \dots, n\rbrace^{3}$ and factoring expectations via mutual independence (Bass (2024, Theorem 21.10)) yields $n$ diagonal triples ($i = j = k$) with $𝔼[Y _ {i}^{3}] = \mu _ {3}$, ${3}n(n - 1)$ two-index triples (e.g., $i = j \ne k$) with $𝔼[Y _ {i}^{2}Y _ {k}] = 𝔼[Y _ {i}^{2}]𝔼[Y _ {k}] = 0$, and $n(n - 1)(n - 2)$ three-distinct-index triples with $𝔼[Y _ {i}]𝔼[Y _ {j}]𝔼[Y _ {k}] = 0$ ($n + 3n(n - 1) + n(n - 1)(n - 2) = n^{3}$), giving $𝔼[Z _ {n}^{3}] = n^{-3/2}(n\mu _ {3}) = \mu _ {3}/n^{1/2}$ (and standardized skewness $𝔼[Z _ {n}^{3}]/\sigma^{3} = (\mu _ {3}/\sigma^{3})/n^{1/2}$ when ${\sigma \gt 0}$).

**Note.** The triple sum and its surviving diagonal terms precede the result. Section 6.17 Higher Moments of Sample Mean. Source passage: Ch_06/Ch_06.md, lines 668-674; proof lines 653-666; manuscript p. 143.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/HigherMomentsAndNormal.lean#L142-L218)
