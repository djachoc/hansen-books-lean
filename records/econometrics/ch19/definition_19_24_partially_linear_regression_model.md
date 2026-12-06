[Econometrics: records](../README.md) / [`ch19`](README.md)

### Definition (19.24 partially linear regression model)

**Depends on:** Definition (19.1 nonparametric regression model)

**Statement.**
To handle discrete regressors and/or reduce the dimensionality we can separate the regression function into a nonparametric and a parametric part. Let the regressors be partitioned as $(X, Z)$ where $X$ and $Z$ are $d$- and $k$-dimensional, respectively. A **partially linear regression model** is

$$
    \begin{aligned}
    Y & =m(X)+Z^{\prime} \beta+e \cr
    𝔼[e \mid X, Z] & =0 .
    \end{aligned} \qquad (19.26)
$$

This model combines two elements. One, it specifies that the CEF is **separable** between $X$ and $Z$ (there are no nonparametric interactions). Two, it specifies that the CEF is linear in the regressors $Z$. These are assumptions which may be true or may be false. In practice it is best to think of the assumptions as approximations.

When some regressors are discrete (as is common in econometric applications) they belong in $Z$. The regressors $X$ must be continuously distributed. In typical applications $X$ is either scalar or two-dimensional. This may not be a restriction in practice as many econometric applications only have a small number of continuously distributed regressors.

**Note (addendum).** Mathematical completion (semiparametric identification): Assume $𝔼\vert Y\vert \lt \infty$ and $𝔼\Vert Z\Vert^{2} \lt \infty$ so $𝔼[Y \mid X]$ and $𝔼[Z \mid X]$ exist in $L^{1}$ and $L^{2}$. Separate identification of $(\beta, m)$ in (19.26) fails if $Z \in ℝ^{k}$ contains a constant intercept or any linear combination $c^{\prime}Z$ ($c \in ℝ^{k} \setminus \lbrace0\rbrace$) that coincides almost surely with a measurable function $g(X)$, because $m(X) + Z^{\prime}\beta = (m(X) - g(X)) + Z^{\prime}(\beta + c)$ is observationally equivalent for all $(X, Z)$. Subtracting $𝔼[Y \mid X] = m(X) + 𝔼[Z \mid X]^{\prime}\beta$ from (19.26) yields $Y - 𝔼[Y \mid X] = \widetilde{Z}^{\prime}\beta + e$ with $\widetilde{Z} := Z - 𝔼[Z \mid X]$ and $𝔼[\widetilde{Z}e] = 𝔼[\widetilde{Z}𝔼[e \mid X, Z]] = 𝟎$; hence $\beta$ is uniquely identified (by $\beta = \boldsymbol{\Phi}^{-1}𝔼[\widetilde{Z}(Y - 𝔼[Y \mid X])]$) if and only if the expected conditional covariance matrix $\boldsymbol{\Phi} := 𝔼[\widetilde{Z}\widetilde{Z}^{\prime}] = 𝔼[\mathop{\mathrm{var}}\nolimits(Z \mid X)] \in ℝ^{k \times k}$ is symmetric positive definite ($\boldsymbol{\Phi} \gt 0$; Robinson (1988, Section 3); Li and Racine (2007, Section 7.1.1)), after which $m(X) = 𝔼[Y - Z^{\prime}\beta \mid X]$ is uniquely identified $P _ {X}$-a.s.

**Note.** Section 19.24 Partially Linear Regression. Source passage: Ch_19/Ch_19.md, lines 907-918; manuscript p. 698.

**Note (references).** (1) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (2) Robinson, Peter R. (1988) “Root-n-consistent semiparametric regression,” *Econometrica*, 56, 931-954. · [DOI 10.2307/1912705](https://doi.org/10.2307/1912705)
