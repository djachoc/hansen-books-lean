[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.13 factor model)

**Depends on:** none

**Statement.**
Let $X=\left(X _ {1}, \ldots, X _ {k}\right)^{\prime}$ be a $k \times 1$ random vector (for example the seven test scores described in the previous section). Assume that the elements of $X$ are scaled to have mean zero and unit variance.

A **single factor model** for $X$ is

$$
    X=\lambda F+u \qquad (11.22)
$$

where $\lambda \in ℝ^{k}$ are **factor loadings**, $F \in ℝ$ is a **common factor**, and $u \in ℝ^{k}$ is a random error. The factor $F$ is individual-specific while the coefficient $\lambda$ is common across individuals. The model (11.22) specifies that correlation between the elements of $X$ is due to the common factor $F$. In the student test score example it is intuitive to think of $F$ as a student's scholastic "aptitude"; in this case the vector $\lambda$ describes how scholastic aptitude affects the seven subject scores.

A multiple factor model has $r\lt k$ factors. We write the model as

$$
    X=\Lambda F+u \qquad (11.23)
$$

where $\Lambda$ is a $k \times r$ matrix of factor loadings and $F=\left(F _ {1}, \ldots, F _ {r}\right)^{\prime}$ is an $r \times 1$ vector of factors. In the student test score example possible factors could be "math aptitude", "language skills", "social skills", "artistic ability", "creativity", etc. The factor loading matrix $\Lambda$ indicates the effect of each factor on each test score. The number of factors $r$ is taken as known. We discuss selection of $r$ later.

The error vector $u$ is assumed to be mean zero, uncorrelated with $F$, and (under correct specification) to have mutually uncorrelated elements. We write its covariance matrix as $\Psi=𝔼\left[u u^{\prime}\right]$. The factor vector $F$ can either be treated as random or as a regressor. In this section we treat $F$ as random; in the next we treat $F$ as regressors. The random factors $F$ are assumed mean zero and are normalized so that $𝔼\left[F F^{\prime}\right]=$ $𝑰 _ {r}$.

**Note (addendum).** Mathematical completion: In the random-factor specification ($1 \le r \lt k$), assume $F : \Omega \to ℝ^{r}$ and $u : \Omega \to ℝ^{k}$ have finite second moments with $𝔼[F] = 0$, $𝔼[u] = 0$, $𝔼[FF^{\prime}] = 𝑰 _ {r}$, $𝔼[Fu^{\prime}] = 0$ ($r \times k$), and—in the strict (exact) factor model—diagonal idiosyncratic covariance $\Psi = 𝔼[uu^{\prime}] = \mathop{\mathrm{diag}}\nolimits(\psi _ {1}, \dots, \psi _ {k})$ with $\psi _ {j} \ge 0$. Standardizing each coordinate $X _ {j}$ to unit variance ($𝔼[X _ {j}^{2}] = 1$) constrains the $j$-th row $\Lambda _ {j\cdot}$ of $\Lambda$ and uniqueness $\psi _ {j}$ via $\Vert\Lambda _ {j\cdot}\Vert^{2} + \psi _ {j} = \sum _ {\ell=1}^{r}\Lambda _ {j\ell}^{2} + \psi _ {j} = 1$, implying $0 \le \psi _ {j} \le 1$ and $\Vert\Lambda _ {j\cdot}\Vert^{2} \le 1$ for every $j = 1, \dots, k$.

**Note.** Section 11.13 Factor Models. Source passage: Ch_11/Ch_11.md, lines 853-871; manuscript p. 322-323.
