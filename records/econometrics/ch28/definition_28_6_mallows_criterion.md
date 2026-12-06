[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.6 Mallows criterion)

**Depends on:** none

**Statement.**
Take the homoskedastic regression framework

$$
    \begin{aligned}
    Y & =m+e \cr
    m & =m(X) \cr
    𝔼[e \mid X] & =0 \cr
    𝔼\left[e^{2} \mid X\right] & =\sigma^{2} .
    \end{aligned}
$$

Write the first equation in vector notation for the $n$ observations as $𝒀=𝒎+𝒆$. Let $\widehat{𝒎}=𝑨 𝒀$ be a linear estimator of $𝒎$, meaning that $𝑨$ is some $n \times n$ function of the regressor matrix $𝑿$ only. The residuals are $\widehat{𝒆}=𝒀-\widehat{𝒎}$. The class of linear estimators includes least squares, weighted least squares, kernel regression, local linear regression, and series regression. For example, the least squares estimator using a regressor matrix $𝒁$ is the case $𝑨=𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime}$.

Mallows (1973) proposed the criterion

$$
    C _ {p}=\widehat{𝒆}^{\prime} \widehat{𝒆}+2 \widetilde{\sigma}^{2} \mathop{\mathrm{tr}}\nolimits(𝑨) \qquad (28.14)
$$

where $\widetilde{\sigma}^{2}$ is a preliminary estimator of $\sigma^{2}$ (typically based on fitting a large model). In the case of least squares regression with $K$ coefficients this simplifies to

$$
    C _ {p}=n \widehat{\sigma}^{2}+2 K \widetilde{\sigma}^{2} . \qquad (28.15)
$$

**Note (addendum).** Mathematical completion: Well-posedness of (28.14) requires $𝑨 = 𝑨(𝑿) \in ℝ^{n \times n}$ to be $\sigma(𝑿)$-measurable (not depending on $𝒀$); $𝑨$ need *not* be symmetric or idempotent (for example, Nadaraya–Watson kernel and $k$-nearest-neighbor smoothers have asymmetric $𝑨$; Li and Racine (2007, Section 14.4)). In the least squares specialization (28.15) with regressor matrix $𝒁 \in ℝ^{n \times K}$, $𝑨 = 𝒁(𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}$ requires $\mathop{\mathrm{rank}}\nolimits(𝒁) = K \le n$, under which cyclic trace invariance gives $\mathop{\mathrm{tr}}\nolimits(𝑨) = \mathop{\mathrm{tr}}\nolimits((𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}𝒁) = \mathop{\mathrm{tr}}\nolimits(𝑰 _ {K}) = K$ (`Theorem 3.6`).

**Note.** Defines Mallows' $C _ p$ criterion (28.14) for a general linear estimator $\widehat{𝒎}=𝑨𝒀$ in a homoskedastic regression model and its least squares specialization (28.15). Section 28.6 Mallows Criterion. Source passage: Ch_28/Ch_28.md, lines 269-292; manuscript p. 876.

**Note (references).** (1) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (2) Mallows, C. L. (1973): “Some comments on $C _ p$,” *Technometrics*, 15, 661-675. · [DOI 10.1080/00401706.1973.10489103](https://doi.org/10.1080/00401706.1973.10489103)
