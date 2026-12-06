[Econometrics: records](../README.md) / [`ch11`](../ch11.md) / part 5 of 6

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

---

### Definition (11.13 communality and uniqueness)

**Depends on:** Definition (11.13 factor model)

**Statement.**
The assumptions imply that the correlation matrix $\Sigma=𝔼\left[X X^{\prime}\right]$ equals

$$
    \Sigma=\Lambda \Lambda^{\prime}+\Psi . \qquad (11.24)
$$

The factor analysis literature often describes $\Lambda \Lambda^{\prime}$ as the **communality** and the idiosyncratic error matrix $\Psi$ as the **uniqueness**. The former is the portion of the variance which is explained by the factor model and the latter is the unexplained portion of the variance.

**Note (addendum).** Mathematical completion: Expanding $\Sigma = 𝔼[(\Lambda F + u)(\Lambda F + u)^{\prime}] = \Lambda 𝔼[FF^{\prime}]\Lambda^{\prime} + \Lambda 𝔼[Fu^{\prime}] + 𝔼[uF^{\prime}]\Lambda^{\prime} + 𝔼[uu^{\prime}]$ under $𝔼[FF^{\prime}] = 𝑰 _ {r}$ and $𝔼[Fu^{\prime}] = 0$ yields (11.24) $\Sigma = \Lambda\Lambda^{\prime} + \Psi$, where $\Lambda\Lambda^{\prime} \ge 0$ has $\mathop{\mathrm{rank}}\nolimits(\Lambda\Lambda^{\prime}) = \mathop{\mathrm{rank}}\nolimits(\Lambda) \le r$ and ${\Psi \ge 0}$ (with ${\Sigma \gt 0}$ strictly positive definite whenever ${\Psi \gt 0}$, since $c^{\prime}\Sigma c = \Vert\Lambda^{\prime}c\Vert^{2} + c^{\prime}\Psi c \ge c^{\prime}\Psi c \gt 0$ for all $c \in ℝ^{k} \setminus \lbrace0\rbrace$).

**Note.** Section 11.13 Factor Models. Source passage: Ch_11/Ch_11.md, lines 873-879; manuscript p. 323.

---

### Definition (11.13 Gaussian maximum likelihood factor estimator)

**Depends on:** Definition (11.13 factor model), Definition (11.13 communality and uniqueness)

**Statement.**
The model is often ${ }^{1}$ estimated by **maximum likelihood**. Under joint normality of $(F, u)$ the distribution of $X$ is $\mathrm{N}\left(0, \Lambda \Lambda^{\prime}+\Psi\right)$. The parameters are $\Lambda$ and $\Psi=\mathop{\mathrm{diag}}\nolimits\left(\psi _ {1}, \ldots, \psi _ {k}\right)$. The log-likelihood function of a random sample $\left(X _ {1}, \ldots, X _ {n}\right)$ is

$$
    \ell _ {n}(\Lambda, \Psi)=-\frac{n k}{2} \log (2 \pi)-\frac{n}{2} \log \mathop{\mathrm{det}}\nolimits\left(\Lambda \Lambda^{\prime}+\Psi\right)-\frac{n}{2} \mathop{\mathrm{tr}}\nolimits\left(\left(\Lambda \Lambda^{\prime}+\Psi\right)^{-1} \widehat{\Sigma}\right) . \qquad (11.25)
$$

The MLE $(\widehat{\Lambda}, \widehat{\Psi})$ maximizes $\ell _ {n}(\Lambda, \Psi)$. There is not an algebraic solution so the estimator is found using numerical methods. Fortunately, computational algorithms are available in standard packages. A detailed description and analysis can be found in Anderson (2003, Chapter 14).

**Note (addendum).** Mathematical completion: Well-posedness of (11.25) on $\lbrace(\Lambda, \Psi) \in ℝ^{k \times r} \times ℝ^{k} : \Psi = \mathop{\mathrm{diag}}\nolimits(\psi _ {1}, \dots, \psi _ {k}),\thinspace \Lambda\Lambda^{\prime} + \Psi \gt 0\rbrace$ requires $\widehat{\Sigma} = \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X})(X _ {i} - \bar{X})^{\prime}$ (or $\frac{1}{n}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}$ for centered data): when $\widehat{\Sigma} \gt 0$ (which holds a.s. for $n \gt k$ under a joint Lebesgue density), the Gaussian Kullback–Leibler inequality (`hansen_2022_probabilitystatistics :: Theorem 10.2`; Magnus and Neudecker (2019, Theorem 17.10)) bounds $\ell _ {n}(\Lambda, \Psi) \le -\frac{nk}{2}(\log(2\pi) + 1) - \frac{n}{2}\log\det\widehat{\Sigma} \lt \infty$ from above, whereas on the open uniqueness cone $\psi _ {j} \gt 0$ a finite-sample **Heywood case** can arise in which $\sup\ell _ {n}$ is approached on the boundary $\psi _ {j} \downarrow 0$ (prevented in standard ML implementations by imposing $\psi _ {j} \ge \epsilon \gt 0$; Magnus and Neudecker (2019, Section 17.4)). Furthermore, counting free covariance equations $k(k + 1)/2$ against $k r + k - r(r - 1)/2$ free parameters modulo $O(r)$ rotations yields the necessary Ledermann bound $\frac{1}{2}((k - r)^{2} - (k + r)) \ge 0$ for the factor structure to restrict $\Sigma$ non-trivially.

**Note.** Here Sigma_hat denotes the sample correlation (or covariance) matrix of (X_1, ..., X_n); Footnote 1 notes that other estimators exist in applied factor analysis beyond MLE and principal components. In Stata, the Gaussian MLE is computed with `factor, ml factors(r)`; in R, `factanal(X,factors=r,rotation="none")` computes the MLE and optional `scores`. Section 11.13 Factor Models. Source passage: Ch_11/Ch_11.md, lines 881-887; manuscript p. 323.

**Note (references).** (1) Anderson, Theodore W. (2003): *An Introduction to Multivariate Statistical Analysis*, Third Edition, Wiley. · [ISBN 0-471-36091-0](https://www.wiley.com/en-us/shop/general-introductory-statistics/an-introduction-to-multivariate-statistical-analysis-3rd-edition-p-9780471360919) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Definition (11.13 Bartlett scoring estimator)

**Depends on:** Definition (11.13 factor model), Definition (11.13 Gaussian maximum likelihood factor estimator)

**Statement.**
It is often of interest to estimate the factors $F _ {i}$. Given $\Lambda$ the equation $X _ {i}=\Lambda F _ {i}+u _ {i}$ can be viewed as a regression with coefficient $F _ {i}$. Its least squares estimator is $\widehat{F} _ {i}=\left(\Lambda^{\prime} \Lambda\right)^{-1} \Lambda^{\prime} X _ {i}$. The GLS estimator (taking into account the covariance matrix of $u _ {i}$ ) is $\widehat{F} _ {i}=\left(\Lambda^{\prime} \Psi^{-1} \Lambda\right)^{-1} \Lambda^{\prime} \Psi^{-1} X _ {i}$. This motivates the **Bartlett scoring** estimator

$$
    \widetilde{F} _ {i}=\left(\widehat{\Lambda}^{\prime} \widehat{\Psi}^{-1} \widehat{\Lambda}\right)^{-1} \widehat{\Lambda}^{\prime} \widehat{\Psi}^{-1} X _ {i} .
$$

**Note (addendum).** Mathematical completion: Algebraic well-posedness requires $\mathop{\mathrm{rank}}\nolimits(\Lambda) = r$ for the idealized OLS score $(\Lambda^{\prime}\Lambda)^{-1}\Lambda^{\prime}X _ {i}$, both $\mathop{\mathrm{rank}}\nolimits(\Lambda) = r$ and ${\Psi \gt 0}$ ($\min _ {1 \le j \le k}\psi _ {j} \gt 0$) for the idealized GLS score $\widehat{F} _ {i} = (\Lambda^{\prime}\Psi^{-1}\Lambda)^{-1}\Lambda^{\prime}\Psi^{-1}X _ {i}$, and both $\mathop{\mathrm{rank}}\nolimits(\widehat{\Lambda}) = r$ and $\min _ {1 \le j \le k}\widehat{\psi} _ {j} \gt 0$ (no Heywood zero-uniqueness boundary) for the feasible Bartlett score $\widetilde{F} _ {i}$. Note that $\widetilde{F} _ {i}$ is orthogonally equivariant: replacing $\widehat{\Lambda}$ by $\widehat{\Lambda}𝑮$ ($𝑮 \in O(r){}$) transforms $\widetilde{F} _ {i}$ to $𝑮^{\prime}\widetilde{F} _ {i}$.

**Note.** In Stata, Bartlett factor scores are computed after `factor` using `predict` with the `bartlett` option (printed as `barlett` at the end of Section 11.13). Section 11.13 Factor Models. Source passage: Ch_11/Ch_11.md, lines 891-895; manuscript p. 323.

---

### Result (11.13 mean and variance of idealized Bartlett factor estimator)

**Depends on:** Definition (11.13 factor model), Definition (11.13 Bartlett scoring estimator)

**Regime.** Linear factor model X_i = Lambda F_i + u_i with known full-column-rank Lambda, invertible Psi = E[u_i u_i'], and E[u_i &#124; F_i] = 0 (or fixed F_i with E[u_i] = 0).

**Delivers.** Linear error representation F_hat_i = F_i + (Lambda' Psi^{-1} Lambda)^{-1} Lambda' Psi^{-1} u_i, unbiasedness, and covariance matrix (Lambda' Psi^{-1} Lambda)^{-1} of the idealized GLS factor estimator.

**Statement.**
The idealized version satisfies

$$
    \widehat{F} _ {i}=\left(\Lambda^{\prime} \Psi^{-1} \Lambda\right)^{-1} \Lambda^{\prime} \Psi^{-1}\left(\Lambda F _ {i}+u _ {i}\right)=F _ {i}+\left(\Lambda^{\prime} \Psi^{-1} \Lambda\right)^{-1} \Lambda^{\prime} \Psi^{-1} u _ {i}
$$

which is unbiased for $F _ {i}$ and has variance $\left(\Lambda^{\prime} \Psi^{-1} \Lambda\right)^{-1}$. Thus the Barlett scoring estimator is typically described as "unbiased" though this is actually a property of its idealized version $\widehat{F} _ {i}$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (hypotheses and omitted proof): Assume $\mathop{\mathrm{rank}}\nolimits(\Lambda) = r \le k$, $\Psi = 𝔼[u _ {i}u _ {i}^{\prime}] \gt 0$ (so $\Lambda^{\prime}\Psi^{-1}\Lambda \gt 0$ is nonsingular), and conditional mean-zero and homoskedastic idiosyncratic errors given $F _ {i}$, namely $𝔼[u _ {i} \mid F _ {i}] = 0$ and $𝔼[u _ {i}u _ {i}^{\prime} \mid F _ {i}] = \Psi$ (or treat $F _ {i} \in ℝ^{r}$ as deterministic with $𝔼[u _ {i}] = 0$ and $\mathop{\mathrm{var}}\nolimits[u _ {i}] = \Psi$). *Proof*: Substituting $X _ {i} = \Lambda F _ {i} + u _ {i}$ gives $\widehat{F} _ {i} - F _ {i} = (\Lambda^{\prime}\Psi^{-1}\Lambda)^{-1}\Lambda^{\prime}\Psi^{-1}u _ {i}$. Conditioning on $F _ {i}$ yields $𝔼[\widehat{F} _ {i} \mid F _ {i}] = F _ {i} + (\Lambda^{\prime}\Psi^{-1}\Lambda)^{-1}\Lambda^{\prime}\Psi^{-1}𝔼[u _ {i} \mid F _ {i}] = F _ {i}$ (exact conditional unbiasedness for the realized $F _ {i}$, whereas unconditional $𝔼[\widehat{F} _ {i}] = 0 = 𝔼[F _ {i}]$ holds trivially even for the zero estimator), and $\mathop{\mathrm{var}}\nolimits[\widehat{F} _ {i} \mid F _ {i}] = 𝔼[(\widehat{F} _ {i} - F _ {i})(\widehat{F} _ {i} - F _ {i})^{\prime} \mid F _ {i}] = (\Lambda^{\prime}\Psi^{-1}\Lambda)^{-1}\Lambda^{\prime}\Psi^{-1}\Psi\Psi^{-1}\Lambda(\Lambda^{\prime}\Psi^{-1}\Lambda)^{-1} = (\Lambda^{\prime}\Psi^{-1}\Lambda)^{-1}$ (which also equals the unconditional MSE $𝔼[(\widehat{F} _ {i} - F _ {i})(\widehat{F} _ {i} - F _ {i})^{\prime}]$ under the weaker projection assumptions $𝔼[u _ {i}] = 0$ and $\mathop{\mathrm{var}}\nolimits[u _ {i}] = \Psi$, and achieves the Gauss–Markov minimum conditional variance among conditionally unbiased linear estimators $𝑪X _ {i}$ satisfying $𝑪\Lambda = 𝑰 _ {r}$ by `Theorem 4.5`).

**Note.** Unbiasedness and the variance formula follow directly from the linear error representation in the statement together with E[u_i] = 0 and E[u_i u_i'] = Psi. Section 11.13 Factor Models. Source passage: Ch_11/Ch_11.md, lines 897-903; manuscript p. 323-324.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L1726-L1917)

---

### Definition (11.13 regression scoring estimator)

**Depends on:** Definition (11.13 factor model), Definition (11.13 communality and uniqueness), Definition (11.13 Gaussian maximum likelihood factor estimator)

**Statement.**
A second estimator for the factors can be constructed from the multivariate linear projection of $F$ on $X$. This is $F=𝑨 X+\xi$ where the coefficient matrix $𝑨$ is $r \times k$. The coefficient matrix equals

$$
    𝑨=𝔼\left[F X^{\prime}\right] 𝔼\left[X X^{\prime}\right]^{-1}=\Lambda^{\prime} \Sigma^{-1},
$$

the second equation using $𝔼\left[F X^{\prime}\right]=𝔼\left[F(\Lambda F+u)^{\prime}\right]=𝔼\left[F F^{\prime}\right] \Lambda^{\prime}+𝔼\left[F u^{\prime}\right]=\Lambda^{\prime}$. The predicted value of $F _ {i}$ is $F _ {i}^{\ast}=𝑨 X _ {i}=\Lambda^{\prime} \Sigma^{-1} X _ {i}$. This motivates the **regression scoring** estimator

$$
    \bar{F} _ {i}=\widehat{\Lambda}^{\prime} \widehat{\Sigma}^{-1} X _ {i} .
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $\Sigma = \Lambda\Lambda^{\prime} + \Psi \gt 0$ (guaranteed whenever ${\Psi \gt 0}$) for $F _ {i}^{\ast} = \Lambda^{\prime}\Sigma^{-1}X _ {i}$, and $\widehat{\Sigma} \gt 0$ (or model-implied $\widehat{\Lambda}\widehat{\Lambda}^{\prime} + \widehat{\Psi} \gt 0$, which equals $\widehat{\Sigma}$ on the score subspace at a Gaussian ML stationary point; Magnus and Neudecker (2019, Theorem 17.11)) for $\bar{F} _ {i}$. When ${\Psi \gt 0}$, applying the Sherman–Morrison–Woodbury identity (`Result (A.6 Woodbury matrix identity)`: $(\Psi + \Lambda\Lambda^{\prime})^{-1} = \Psi^{-1} - \Psi^{-1}\Lambda(𝑰 _ {r} + \Lambda^{\prime}\Psi^{-1}\Lambda)^{-1}\Lambda^{\prime}\Psi^{-1}$) gives $\Lambda^{\prime}\Sigma^{-1} = (𝑰 _ {r} + \Lambda^{\prime}\Psi^{-1}\Lambda)^{-1}\Lambda^{\prime}\Psi^{-1}$, showing that when $\mathop{\mathrm{rank}}\nolimits(\Lambda) = r$, $F _ {i}^{\ast} = (𝑰 _ {r} + (\Lambda^{\prime}\Psi^{-1}\Lambda)^{-1})^{-1}\widehat{F} _ {i}$ shrinks the idealized Bartlett estimator $\widehat{F} _ {i}$ toward ${0}$ (and under joint normality $(F _ {i}^{\prime}, u _ {i}^{\prime})^{\prime} \sim \mathrm{N}(0, \mathop{\mathrm{diag}}\nolimits(𝑰 _ {r}, \Psi))$, $F _ {i}^{\ast} = 𝔼[F _ {i} \mid X _ {i}]$ is the exact posterior/conditional mean).

**Note.** Section 11.13 Factor Models. Source passage: Ch_11/Ch_11.md, lines 905-915; manuscript p. 324.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Result (11.13 bias and MSE of idealized regression scoring estimator)

**Depends on:** Definition (11.13 Bartlett scoring estimator), Result (11.13 mean and variance of idealized Bartlett factor estimator), Definition (11.13 regression scoring estimator)

**Regime.** Random factor model X_i = Lambda F_i + u_i with E[F_i] = 0, E[F_i F_i'] = I_r, E[u_i] = 0, E[F_i u_i'] = 0, and Sigma = Lambda Lambda' + Psi > 0.

**Delivers.** Conditional expectation Lambda' Sigma^{-1} Lambda F_i (shrinkage bias given F_i), unconditional MSE matrix, and positive definite MSE dominance over the idealized Bartlett estimator.

**Statement.**
The idealized version $F _ {i}^{\ast}$ has conditional expectation $\Lambda^{\prime} \Sigma^{-1} \Lambda F _ {i}$ and is thus biased for $F _ {i}$. Hence the regression scoring estimator $\bar{F} _ {i}$ is often described as "biased". Some algebraic manipulations reveal that $F _ {i}^{\ast}$ has MSE $𝑰 _ {r}-\Lambda^{\prime}\left(\Lambda^{\prime} \Lambda+\Psi\right)^{-1} \Lambda$ which is smaller (in a positive definite sense) than the MSE of the idealized Bartlett estimator $\widehat{F} _ {i}$.

**Proof.** Not proved in source.

**Note (printed slip).** The MSE of $F _ {i}^{\ast}$ is printed as $𝑰 _ {r}-\Lambda^{\prime}\left(\Lambda^{\prime}\Lambda+\Psi\right)^{-1}\Lambda$, where $\Lambda^{\prime}\Lambda$ ($r\times r$) and $\Psi$ ($k\times k$) are non-conformable; read $𝑰 _ {r}-\Lambda^{\prime}\left(\Lambda\Lambda^{\prime}+\Psi\right)^{-1}\Lambda=𝑰 _ {r}-\Lambda^{\prime}\Sigma^{-1}\Lambda$.

**Note (addendum).** Mathematical completion (omitted proof of conditional bias, MSE, and strict Loewner dominance): Assume $𝔼[F _ {i}] = 0$, $𝔼[F _ {i}F _ {i}^{\prime}] = 𝑰 _ {r}$, $𝔼[u _ {i}] = 0$, $𝔼[u _ {i} \mid F _ {i}] = 0$ (used for the conditional expectation claim; unconditional MSE requires only $𝔼[F _ {i}u _ {i}^{\prime}] = 0$), $\Psi = 𝔼[u _ {i}u _ {i}^{\prime}] \gt 0$ (so $\Sigma = \Lambda\Lambda^{\prime} + \Psi \gt 0$), and $\mathop{\mathrm{rank}}\nolimits(\Lambda) = r$ (so $𝑴 := \Lambda^{\prime}\Psi^{-1}\Lambda \gt 0$ and the idealized Bartlett estimator $\widehat{F} _ {i}$ is defined). *Proof*: (1) *Conditional bias*: Given $F _ {i}$, $𝔼[F _ {i}^{\ast} \mid F _ {i}] = \Lambda^{\prime}\Sigma^{-1}(\Lambda F _ {i} + 𝔼[u _ {i} \mid F _ {i}]) = \Lambda^{\prime}\Sigma^{-1}\Lambda F _ {i}$, which equals $F _ {i}$ only at $F _ {i} = 0$ because, by the Woodbury identity (`Result (A.6 Woodbury matrix identity)`), $\Lambda^{\prime}\Sigma^{-1}\Lambda = 𝑴 - 𝑴(𝑰 _ {r} + 𝑴)^{-1}𝑴 = 𝑴(𝑰 _ {r} + 𝑴)^{-1} = 𝑰 _ {r} - (𝑰 _ {r} + 𝑴)^{-1}$, so the conditional bias $(\Lambda^{\prime}\Sigma^{-1}\Lambda - 𝑰 _ {r})F _ {i} = -(𝑰 _ {r} + 𝑴)^{-1}F _ {i} \ne 0$ whenever $F _ {i} \ne 0$. (2) *Unconditional MSE*: Using $𝔼[X _ {i}X _ {i}^{\prime}] = \Sigma$ and $𝔼[F _ {i}X _ {i}^{\prime}] = 𝔼[F _ {i}(\Lambda F _ {i} + u _ {i})^{\prime}] = \Lambda^{\prime}$, expanding $(F _ {i}^{\ast} - F _ {i})(F _ {i}^{\ast} - F _ {i})^{\prime} = (\Lambda^{\prime}\Sigma^{-1}X _ {i} - F _ {i})(\Lambda^{\prime}\Sigma^{-1}X _ {i} - F _ {i})^{\prime}$ in expectation gives $\mathop{\mathrm{MSE}}\nolimits(F _ {i}^{\ast}) = \Lambda^{\prime}\Sigma^{-1}\Sigma\Sigma^{-1}\Lambda - \Lambda^{\prime}\Sigma^{-1}\Lambda - \Lambda^{\prime}\Sigma^{-1}\Lambda + 𝑰 _ {r} = 𝑰 _ {r} - \Lambda^{\prime}\Sigma^{-1}\Lambda = 𝑰 _ {r} - \Lambda^{\prime}(\Lambda\Lambda^{\prime} + \Psi)^{-1}\Lambda = (𝑰 _ {r} + 𝑴)^{-1}$ (correcting the printed $\Lambda^{\prime}\Lambda + \Psi$). (3) *Strict positive-definite dominance*: Comparing with $\mathop{\mathrm{MSE}}\nolimits(\widehat{F} _ {i}) = 𝑴^{-1}$ from `Result (11.13 mean and variance of idealized Bartlett factor estimator)`, we obtain $\mathop{\mathrm{MSE}}\nolimits(\widehat{F} _ {i}) - \mathop{\mathrm{MSE}}\nolimits(F _ {i}^{\ast}) = 𝑴^{-1} - (𝑰 _ {r} + 𝑴)^{-1} = 𝑴^{-1}((𝑰 _ {r} + 𝑴) - 𝑴)(𝑰 _ {r} + 𝑴)^{-1} = 𝑴^{-1}(𝑰 _ {r} + 𝑴)^{-1} = (𝑴 + 𝑴^{2})^{-1} \gt 0$ strictly positive definite since $𝑴 \gt 0$ implies $𝑴 + 𝑴^{2} \gt 0$.

**Note.** Section 11.13 Factor Models. Source passage: Ch_11/Ch_11.md, lines 917-917; manuscript p. 324.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L1919-L2281)

---

### Result (11.13 rotational non-identification of factor loadings and factors)

**Depends on:** Definition (11.13 factor model)

**Regime.** Multiple factor model X = Lambda F + u with E[F F'] = I_r and any r x r orthogonal matrix G (G G' = G' G = I_r).

**Delivers.** Observational equivalence of (Lambda, F) and rotated pair (Lambda G, G' F).

**Statement.**
The factor loadings $\Lambda$ and factors $F$ are not separately identified.

**Proof.**
To see this, notice that if you replace $(\Lambda, F)$ with $\Lambda^{\ast}=\Lambda 𝑮$ and $F^{\ast}=𝑮^{\prime} F$ where $𝑮$ is $r \times r$ and orthonormal then the regression model is identical.

**Note (addendum).** Mathematical completion: For any orthogonal matrix $𝑮 \in O(r)$ ($𝑮^{\prime}𝑮 = 𝑮𝑮^{\prime} = 𝑰 _ {r}$; note that even for $r = 1$, $O(1) = \lbrace\pm 1\rbrace$ gives sign non-identification $(-\lambda, -F)$, while for $r \ge 2$, $\dim O(r) = r(r - 1)/2 \ge 1$ gives a continuum of rotations), setting $\Lambda^{\ast} := \Lambda 𝑮$ and $F^{\ast} := 𝑮^{\prime}F$ preserves *all* defining conditions of `Definition (11.13 factor model)` simultaneously: $\Lambda^{\ast}F^{\ast} + u = \Lambda 𝑮𝑮^{\prime}F + u = \Lambda F + u = X$, $𝔼[F^{\ast}] = 𝑮^{\prime}𝔼[F] = 0$, $𝔼[F^{\ast}F^{\ast\prime}] = 𝑮^{\prime}𝔼[FF^{\prime}]𝑮 = 𝑮^{\prime}𝑰 _ {r}𝑮 = 𝑰 _ {r}$, $𝔼[F^{\ast}u^{\prime}] = 𝑮^{\prime}𝔼[Fu^{\prime}] = 0$, $\Lambda^{\ast}\Lambda^{\ast\prime} + \Psi = \Lambda 𝑮𝑮^{\prime}\Lambda^{\prime} + \Psi = \Sigma$, and if $F \sim \mathrm{N} _ {r}(0, 𝑰 _ {r})$ then $F^{\ast} \sim \mathrm{N} _ {r}(0, 𝑰 _ {r})$ (`Theorem 5.2`). Eliminating rotational ambiguity requires $r(r - 1)/2$ constraints plus $r$ column-sign conventions (such as $\Lambda^{\prime}\Psi^{-1}\Lambda$ diagonal with strictly descending positive diagonal entries, or $\Lambda _ {1:r, 1:r}$ lower triangular with strictly positive diagonal), after first ensuring $(\Lambda\Lambda^{\prime}, \Psi)$ is identified from $\Sigma$ (e.g. via the row-deletion rank condition of Anderson and Rubin (1956)).

**Note.** The immediately following sentence verifies that Lambda^* F^* = (Lambda G)(G' F) = Lambda F while preserving orthonormality. Section 11.13 Factor Models. Source passage: Ch_11/Ch_11.md, lines 921-921; proof lines 922-922; manuscript p. 324.

**Note (references).** (1) Anderson, Theodore W. and Herman Rubin (1956): “Statistical inference in factor analysis,” in Jerzy Neyman (editor) *Proceedings of the Third Berkeley Symposium on Mathematical Statistics and Probability*, Volume 5, 111-150, University of California Press. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L2283-L2312). Also: [`result_11_13_rotational_non_identification_factor_normalization`](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L2314-L2367)

---

### Definition (11.14 approximate factor model and least squares estimator)

**Depends on:** Definition (11.13 factor model)

**Statement.**
The **approximate factor model** was introduced by Chamberlain and Rothschild (1983). It is the same as (11.23) but relaxes the assumption on the idiosyncratic error $u$ so that the covariance matrix $\Psi=$ $𝔼\left[u u^{\prime}\right]$ is left unrestricted. In this context the Gaussian MLE of the previous section is misspecified.

Chamberlain and Rothschild (and the literature which followed) proposed estimation by least squares. The idea is to treat the factors as unknown regressors and simultaneously estimate the factors $F _ {i}$ and factor loadings $\Lambda$. We first describe the estimation method.

Let $\left(X _ {1}, \ldots, X _ {n}\right)$ be a sample centered at sample means. The least squares criterion is

$$
    \frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\Lambda F _ {i}\right)^{\prime}\left(X _ {i}-\Lambda F _ {i}\right) .
$$

Let $\left(\widehat{\Lambda}, \widehat{F} _ {1}, \ldots, \widehat{F} _ {n}\right)$ be the joint minimizers. As $\Lambda$ and $F _ {i}$ are not separately identified a normalization is needed. For compatibility with the notation of the previous section we use $n^{-1} \sum _ {i=1}^{n} \widehat{F} _ {i} \widehat{F} _ {i}^{\prime}=𝑰 _ {r}$.

**Referenced equations:**

$$
    X=\Lambda F+u \qquad (11.23)
$$

**Note (addendum).** Mathematical completion: Stacking the sample-mean-centered observations into $𝑿 _ {\mathrm{mat}} := [X _ {1}, \dots, X _ {n}]^{\prime} \in ℝ^{n \times k}$ ($𝟏 _ {n}^{\prime}𝑿 _ {\mathrm{mat}} = 0$) and $𝑭 := [F _ {1}, \dots, F _ {n}]^{\prime} \in ℝ^{n \times r}$ turns the criterion into the Eckart–Young Frobenius-norm problem $\min _ {\Lambda, 𝑭} n^{-1}\Vert 𝑿 _ {\mathrm{mat}} - 𝑭\Lambda^{\prime}\Vert _ {F}^{2}$ subject to $n^{-1}𝑭^{\prime}𝑭 = 𝑰 _ {r}$. Feasibility of $n^{-1}𝑭^{\prime}𝑭 = 𝑰 _ {r}$ requires $n \ge r$ (and for centered factors $𝟏 _ {n}^{\prime}𝑭 = 0$, $n \ge r + 1$). Note that $n^{-1}𝑭^{\prime}𝑭 = 𝑰 _ {r}$ alone still leaves $O(r)$ rotational non-uniqueness $(\widehat{\Lambda}𝑮, \widehat{𝑭}𝑮)$ ($𝑮 \in O(r){}$); pinning down a canonical representative additionally imposes $\widehat{\Lambda}^{\prime}\widehat{\Lambda}$ diagonal with descending diagonal entries, as selected in `Theorem 11.9`.

**Note.** Section 11.14 Approximate Factor Models. Source passage: Ch_11/Ch_11.md, lines 933-943; manuscript p. 325.

**Note (references).** (1) Chamberlain, Gary and Michael Rothschild (1983): “Arbitrage, factor structure, and mean-variance analysis on large asset markets,” *Econometrica*, 51, 1281-1304. · [DOI 10.2307/1912275](https://doi.org/10.2307/1912275)

---

### Theorem 11.9

**Depends on:** Definition (11.14 approximate factor model and least squares estimator)

**Regime.** Centered sample (X_1, ..., X_n) in R^k minimizing the joint least squares factor criterion subject to n^{-1} sum\_{i=1}^n F_hat_i F_hat_i' = I_r with positive first r eigenvalues of Sigma_hat; no moment condition.

**Delivers.** Closed-form eigendecomposition solution Lambda_hat = H_hat D_hat^{1/2} and F_hat_i = D_hat^{-1/2} H_hat' X_i for the principal-components factor estimator.

**Statement.**
**Theorem 11.9** The least squares estimator of the factor model (11.23) under the normalization $n^{-1} \sum _ {i=1}^{n} \widehat{F} _ {i} \widehat{F} _ {i}^{\prime}=𝑰 _ {r}$ has the following solution:

1. Let $\widehat{𝑫}=\mathop{\mathrm{diag}}\nolimits\left[\widehat{d} _ {1}, \ldots, \widehat{d} _ {r}\right]$ and $\widehat{𝑯}=\left[\widehat{h} _ {1}, \ldots, \widehat{h} _ {r}\right]$ be the first $r$ eigenvalues and eigenvectors of the sample covariance matrix $\widehat{\Sigma}$.
2. $\widehat{\Lambda}=\widehat{𝑯} \widehat{𝑫}^{1 / 2}$.
3. $\widehat{F} _ {i}=\widehat{𝑫}^{-1 / 2} \widehat{𝑯}^{\prime} X _ {i}$.

**Referenced equations:**

$$
    X=\Lambda F+u \qquad (11.23)
$$

**Proof.**
We use a concentration argument to find the solution. As described in the previous section, each observation satisfies the multivariate equation $X _ {i}=\Lambda F _ {i}+u _ {i}$. For fixed $\Lambda$ this is a set of $k$ equations with $r$ unknowns $F _ {i}$. The least squares solution is $\widehat{F} _ {i}(\Lambda)=\left(\Lambda^{\prime} \Lambda\right)^{-1} \Lambda^{\prime} X _ {i}$. Substituting this expression into the least squares criterion the concentrated least squares criterion for $\Lambda$ is

$$
    \begin{aligned}
    \frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\Lambda \widehat{F} _ {i}(\Lambda)\right)^{\prime}\left(X _ {i}-\Lambda \widehat{F} _ {i}(\Lambda)\right) & =\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}-\Lambda\left(\Lambda^{\prime} \Lambda\right)^{-1} \Lambda^{\prime} X _ {i}\right)^{\prime}\left(X _ {i}-\Lambda\left(\Lambda^{\prime} \Lambda\right)^{-1} \Lambda^{\prime} X _ {i}\right) \cr
    & =\frac{1}{n} \sum _ {i=1}^{n}\left(X _ {i}^{\prime} X _ {i}-X _ {i}^{\prime} \Lambda\left(\Lambda^{\prime} \Lambda\right)^{-1} \Lambda^{\prime} X _ {i}\right) \cr
    & =\mathop{\mathrm{tr}}\nolimits[\widehat{\Sigma}]-\mathop{\mathrm{tr}}\nolimits\left[\left(\Lambda^{\prime} \Lambda\right)^{-1} \Lambda^{\prime} \widehat{\Sigma} \Lambda\right]
    \end{aligned}
$$

where $\widehat{\Sigma}=n^{-1} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}$ is the sample covariance matrix. The least squares estimator $\widehat{\Lambda}$ minimizes this criterion. Let $\widehat{𝑫}$ and $\widehat{𝑯}$ be first $r$ eigenvalues and eigenvectors of $\widehat{\Sigma}$. Using the normalization $\Lambda^{\prime} \Lambda=𝑰 _ {r}$, from the extrema results of Section A.15 the minimizer of the least squares criterion is $\widehat{\Lambda}=\widehat{𝑯}$. More broadly any rotation of $\widehat{𝑯}$ is valid. Consider $\widehat{\Lambda}=\widehat{𝑯} \widehat{𝑫}^{1 / 2}$. Recall the expression for the factors $\widehat{F} _ {i}(\Lambda)=$ $\left(\Lambda^{\prime} \Lambda\right)^{-1} \Lambda^{\prime} X _ {i}$. We find that the estimated factors are

$$
    \widehat{F} _ {i}=\left(\widehat{𝑫}^{1 / 2} \widehat{𝑯}^{\prime} \widehat{𝑯} \widehat{𝑫}^{1 / 2}\right)^{-1} \widehat{𝑫}^{1 / 2} \widehat{𝑯}^{\prime} X _ {i}=\widehat{𝑫}^{-1 / 2} \widehat{𝑯}^{\prime} X _ {i} .
$$

We calculate that

$$
    n^{-1} \sum _ {i=1}^{n} \widehat{F} _ {i} \widehat{F} _ {i}^{\prime}=\widehat{𝑫}^{-1 / 2} \widehat{𝑯}^{\prime} \widehat{\Sigma} \widehat{𝑯} \widehat{𝑫}^{-1 / 2 \prime}=\widehat{𝑫}^{-1 / 2} \widehat{𝑫} \widehat{𝑫}^{-1 / 2 \prime}=𝑰 _ {r}
$$

which is the desired normalization. This shows that the rotation $\widehat{\Lambda}=\widehat{𝑯} \widehat{𝑫}^{1 / 2}$ produces factor estimates satisfying this normalization.

We have proven the following result.

**Note (addendum).** Mathematical completion (rank/uniqueness hypotheses and complete Ky Fan trace proof): Assume $n \ge r \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(\widehat{\Sigma}) \ge r$, so the ordered eigenvalues $\widehat{d} _ {1} \ge \dots \ge \widehat{d} _ {k} \ge 0$ of $\widehat{\Sigma} = \frac{1}{n}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}$ satisfy $\widehat{d} _ {r} \gt 0$ (required for $\widehat{𝑫}^{-1/2}$ in part 3 to exist; if $\widehat{d} _ {r} = 0$, $\widehat{𝑫}$ is singular). Also note that for any $𝑮 \in O(r)$, $(\widehat{\Lambda}𝑮, 𝑮^{\prime}\widehat{F} _ {i})$ attains the identical minimum objective value $\sum _ {j=r+1}^{k}\widehat{d} _ {j}$ while still satisfying $n^{-1}\sum _ {i=1}^{n}(𝑮^{\prime}\widehat{F} _ {i})(𝑮^{\prime}\widehat{F} _ {i})^{\prime} = 𝑰 _ {r}$; parts 1–3 select the canonical representative satisfying the additional diagonal-loading normalization $\widehat{\Lambda}^{\prime}\widehat{\Lambda} = \widehat{𝑫}$ (unique up to $r$ column sign flips ${\pm 1}$ iff $\widehat{d} _ {1} \gt \dots \gt \widehat{d} _ {r} \gt \widehat{d} _ {r+1}$). *Complete global-optimality proof* (covering rank-deficient candidates $\Lambda$ without assuming $\Lambda^{\prime}\Lambda$ invertible; cf. Magnus and Neudecker (2019, Theorem 11.13) and Magnus and Neudecker (2019, Theorem 17.7)): For *any* $\Lambda \in ℝ^{k \times r}$ and $(F _ {1}, \dots, F _ {n})$ with $n^{-1}\sum _ {i=1}^{n}F _ {i}F _ {i}^{\prime} = 𝑰 _ {r}$, choose an $r$-dimensional subspace $𝒮 \supseteq \mathop{\mathrm{col}}\nolimits(\Lambda)$ spanned by $𝑼 \in ℝ^{k \times r}$ with $𝑼^{\prime}𝑼 = 𝑰 _ {r}$. Orthogonal projection onto $𝒮$ gives $\Vert X _ {i} - \Lambda F _ {i}\Vert^{2} \ge \Vert X _ {i} - 𝑼𝑼^{\prime}X _ {i}\Vert^{2} = X _ {i}^{\prime}X _ {i} - X _ {i}^{\prime}𝑼𝑼^{\prime}X _ {i}$ for each $i$, so $\frac{1}{n}\sum _ {i=1}^{n}\Vert X _ {i} - \Lambda F _ {i}\Vert^{2} \ge \mathop{\mathrm{tr}}\nolimits(\widehat{\Sigma}) - \mathop{\mathrm{tr}}\nolimits(𝑼^{\prime}\widehat{\Sigma}𝑼)$. Expanding $\widehat{\Sigma} = \sum _ {j=1}^{k}\widehat{d} _ {j}\widehat{h} _ {j}\widehat{h} _ {j}^{\prime}$ (`Theorem A.3`) and setting $p _ {j} := \Vert 𝑼^{\prime}\widehat{h} _ {j}\Vert^{2} \in [0, 1]$ gives $\sum _ {j=1}^{k}p _ {j} = \mathop{\mathrm{tr}}\nolimits(𝑼^{\prime}(\sum _ {j=1}^{k}\widehat{h} _ {j}\widehat{h} _ {j}^{\prime})𝑼) = \mathop{\mathrm{tr}}\nolimits(𝑰 _ {r}) = r$ and $\mathop{\mathrm{tr}}\nolimits(𝑼^{\prime}\widehat{\Sigma}𝑼) = \sum _ {j=1}^{k}\widehat{d} _ {j}p _ {j} = \sum _ {j=1}^{r}\widehat{d} _ {j} - \sum _ {j=1}^{r}(\widehat{d} _ {j} - \widehat{d} _ {r})(1 - p _ {j}) - \sum _ {j=r+1}^{k}(\widehat{d} _ {r} - \widehat{d} _ {j})p _ {j} \le \sum _ {j=1}^{r}\widehat{d} _ {j}$ (`Result (A.15 quadratic form and trace extrema)`). Evaluating at $\widehat{\Lambda} = \widehat{𝑯}\widehat{𝑫}^{1/2}$ and $\widehat{F} _ {i} = \widehat{𝑫}^{-1/2}\widehat{𝑯}^{\prime}X _ {i}$ gives $\widehat{\Lambda}\widehat{F} _ {i} = \widehat{𝑯}\widehat{𝑯}^{\prime}X _ {i}$, achieving the lower bound $\mathop{\mathrm{tr}}\nolimits(\widehat{\Sigma}) - \sum _ {j=1}^{r}\widehat{d} _ {j} = \sum _ {j=r+1}^{k}\widehat{d} _ {j}$ while satisfying $n^{-1}\sum _ {i=1}^{n}\widehat{F} _ {i}\widehat{F} _ {i}^{\prime} = 𝑰 _ {r}$.

**Note.** Section 11.14 proves Theorem 11.9 in the text immediately preceding the box by concentrating out F_i(Lambda), applying the trace-maximization result of Appendix A.15 to Sigma_hat, and verifying the normalization. In the commentary following Theorem 11.9, the scalar formula for the j-th factor score prints X without its observation subscript i (F_hat\_{ji} = d_hat_j^{-1/2} h_hat_j' X_i). In Stata, this estimator is computed with `factor, pcf factors(r)` followed by `predict`. Section 11.14 Approximate Factor Models. Source passage: Ch_11/Ch_11.md, lines 971-975; proof lines 945-969; manuscript p. 325.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L2371-L3047)

---

### Result (11.14 fixed-k inconsistency of principal components factor loadings)

**Depends on:** Definition (11.13 communality and uniqueness), Theorem 11.9

**Regime.** Fixed dimension k as n -> infty; Sigma_hat ->\_p Sigma = Lambda Lambda' + Psi with distinct leading eigenspace and diagonal Psi not proportional to I_k.

**Delivers.** Asymptotic inconsistency of the principal-components loading estimator Lambda_hat for the range space of Lambda when k is fixed.

**Statement.**
Unfortunately, $\widehat{\Lambda}$ is inconsistent for $\Lambda$ if $k$ is fixed, as we now show.

**Proof.**
By the WLLN and CMT, $\widehat{\Sigma} \xrightarrow[p]{ } \Sigma$ and $\widehat{𝑯} \xrightarrow[p]{ } 𝑯$, the first $r$ eigenvectors of $\Sigma$. When $\Psi$ is diagonal, the eigenvectors of $\Sigma=\Lambda \Lambda^{\prime}+\Psi$ do not lie in the range space of $\Lambda$ except in the special case $\Psi=\sigma^{2} 𝑰 _ {k}$. Consequently the estimator $\widehat{\Lambda}$ is inconsistent.

**Note (addendum).** Mathematical completion: Assume $(X _ {i}) _ {i=1}^{n}$ are i.i.d. in $ℝ^{k}$ ($k \gt r \ge 1$ fixed) with $𝔼[X _ {i}] = 0$, $𝔼\Vert X _ {i}\Vert^{2} \lt \infty$, $\Sigma = \Lambda\Lambda^{\prime} + \Psi$ ($\mathop{\mathrm{rank}}\nolimits(\Lambda) = r$), and eigengap $d _ {r}(\Sigma) \gt d _ {r+1}(\Sigma)$ so the $\text{rank-}r$ leading spectral projector $\widehat{𝑯}\widehat{𝑯}^{\prime} \xrightarrow{p} 𝑯𝑯^{\prime}$ by `Theorem 6.2` and `Theorem 6.6`. Two precise qualifications sharpen the proof's claim about $\mathop{\mathrm{col}}\nolimits(𝑯)$ vs $\mathop{\mathrm{col}}\nolimits(\Lambda)$: (1) *Subspace misalignment*: For symmetric ${\Psi \ge 0}$, $\mathop{\mathrm{col}}\nolimits(\Lambda)$ is spanned by $r$ eigenvectors of $\Sigma = \Lambda\Lambda^{\prime} + \Psi$ if and only if $\mathop{\mathrm{col}}\nolimits(\Lambda)$ is an invariant subspace of $\Psi$ ($\Psi\Lambda = \Lambda 𝑴$ for an $r \times r$ matrix $𝑴$). When $\Psi = \mathop{\mathrm{diag}}\nolimits(\psi _ {1}, \dots, \psi _ {k})$ and $r = 1$ with all non-zero loadings ($\lambda _ {j} \ne 0$ for all $j = 1, \dots, k$), $\Psi\lambda = c\lambda \iff \psi _ {1} = \dots = \psi _ {k} = \sigma^{2}$ (for example, at $k = 2, r = 1, \lambda = (1, 1)^{\prime}, \Psi = \mathop{\mathrm{diag}}\nolimits(2, 0)$, $\Sigma = \bigl[\substack{3\cr 1}\mkern4mu \substack{1\cr 1}\bigr]$ has leading eigenvector proportional to $(1 + \sqrt{2}, 1)^{\prime} \notin \mathop{\mathrm{span}}\nolimits\lbrace(1, 1)^{\prime}\rbrace$; if some $\lambda _ {j} = 0$, e.g. $\lambda = (2, 0)^{\prime}$ and $\Psi = \mathop{\mathrm{diag}}\nolimits(1, 1/2)$, $h _ {1} = (1, 0)^{\prime}$ can still lie in $\mathop{\mathrm{col}}\nolimits(\lambda)$ even though $\Psi \ne \sigma^{2}𝑰 _ {2}$). (2) *Amplitude inconsistency even when* $\Psi = \sigma^{2}𝑰 _ {k}$ ($\sigma^{2} \gt 0$): Even in the isotropic case $\Psi = \sigma^{2}𝑰 _ {k}$ where $\mathop{\mathrm{col}}\nolimits(𝑯) = \mathop{\mathrm{col}}\nolimits(\Lambda)$, $\widehat{d} _ {j} \xrightarrow{p} \lambda _ {j}(\Lambda^{\prime}\Lambda) + \sigma^{2} \gt \lambda _ {j}(\Lambda^{\prime}\Lambda)$, so $\widehat{\Lambda}\widehat{\Lambda}^{\prime} = \widehat{𝑯}\widehat{𝑫}\widehat{𝑯}^{\prime} \xrightarrow{p} \Lambda\Lambda^{\prime} + \sigma^{2}𝑯𝑯^{\prime} \ne \Lambda\Lambda^{\prime}$ remains upward-biased for fixed $k$ whenever $\sigma^{2} \gt 0$!

**Note.** The next three sentences apply the WLLN and CMT to Sigma_hat and H_hat and note that the leading eigenvectors of Lambda Lambda' + Psi do not span range(Lambda) unless Psi = sigma^2 I_k. Section 11.14 Approximate Factor Models. Source passage: Ch_11/Ch_11.md, lines 981-981; proof lines 982-982; manuscript p. 326.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L3438-L3599)

---

### Assumption 11.1

**Depends on:** Definition (11.14 approximate factor model and least squares estimator)

**Regime.** Approximate factor model in the high-dimensional limit k -> infty with bounded idiosyncratic largest eigenvalue and diverging factor-loading minimum eigenvalue.

**Statement.**
**Assumption 11.1** As $k \rightarrow \infty$

1. $\lambda _ {\text {max }}(\Psi) \leq B\lt\infty$.
2. $\lambda _ {\text {min }}\left(\Lambda^{\prime} \Lambda\right) \rightarrow \infty$ as $k \rightarrow \infty$.

**Note (addendum).** Mathematical completion: Formalize `Assumption 11.1` as an indexed sequence of models $(X _ {(k)}, \Lambda _ {(k)}, \Psi _ {(k)}) _ {k \gt r}$ with fixed factor count $r \ge 1$, $\Lambda _ {(k)} \in ℝ^{k \times r}$, and symmetric $\Psi _ {(k)} = 𝔼[u _ {(k)}u _ {(k)}^{\prime}] \ge 0$: Condition 1 ($\sup _ {k \gt r}\lambda _ {\max}(\Psi _ {(k)}) \le B \lt \infty$) accommodates weak cross-sectional error correlation (for instance $\sup _ {k}\max _ {1 \le j \le k}\sum _ {\ell=1}^{k}\vert\Psi _ {(k),j\ell}\vert \le B$ suffices by Gershgorin's disc theorem, Horn and Johnson (2012, Theorem 6.1.1); Chamberlain and Rothschild (1983)), while Condition 2 ($\lim _ {k \to \infty}\lambda _ {\min}(\Lambda _ {(k)}^{\prime}\Lambda _ {(k)}) = +\infty$, with $\lambda _ {\min}(\Lambda _ {(k)}^{\prime}\Lambda _ {(k)}) \asymp k$ under pervasive strong factors $k^{-1}\Lambda _ {(k)}^{\prime}\Lambda _ {(k)} \to \boldsymbol{\Sigma} _ {\Lambda} \gt 0$) forces $\mathop{\mathrm{rank}}\nolimits(\Lambda _ {(k)}) = r$ for all sufficiently large $k$ and, by Weyl's inequality (Horn and Johnson (2012, Corollary 4.3.15)), separates the $r$ spiked eigenvalues $\lambda _ {r}(\Sigma _ {(k)}) \ge \lambda _ {\min}(\Lambda _ {(k)}^{\prime}\Lambda _ {(k)}) \to \infty$ of $\Sigma _ {(k)} = \Lambda _ {(k)}\Lambda _ {(k)}^{\prime} + \Psi _ {(k)}$ from the bounded bulk $\lambda _ {r+1}(\Sigma _ {(k)}) \le \lambda _ {\max}(\Psi _ {(k)}) \le B$.

**Note.** Here lambda_min(A) and lambda_max(A) denote the smallest and largest eigenvalues of a positive semi-definite matrix A. Section 11.14 Approximate Factor Models. Source passage: Ch_11/Ch_11.md, lines 990-993; manuscript p. 326.

**Note (references).** (1) Chamberlain, Gary and Michael Rothschild (1983): “Arbitrage, factor structure, and mean-variance analysis on large asset markets,” *Econometrica*, 51, 1281-1304. · [DOI 10.2307/1912275](https://doi.org/10.2307/1912275) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L3601-L3614)

---

### Result (11.14 large-k consistency of idealized principal components factor estimator)

**Depends on:** Theorem 11.9, Assumption 11.1

**Regime.** Approximate factor model X_i = Lambda F_i + u_i under population normalization Lambda' Lambda = D, E[u_i] = 0, var[u_i] = Psi, ignoring loading estimation error, as k -> infty; inherited: Assumption 11.1.

**Delivers.** Unbiasedness, variance formula D^{-1} Lambda' Psi Lambda D^{-1}, variance bound B / lambda_min(Lambda' Lambda) -> 0, and consistency F_hat_i ->\_p F_i as k -> infty.

**Statement.**
This shows that $\widehat{F} _ {i}$ is an unbiased estimator for $F _ {i}$ and has variance $\mathop{\mathrm{var}}\nolimits\left[\widehat{F} _ {i}\right]=𝑫^{-1} \Lambda^{\prime} \Psi \Lambda 𝑫^{-1}$. Under Assumption 11.1, $\left\Vert\mathop{\mathrm{var}}\nolimits\left[\widehat{F} _ {i}\right]\right\Vert \leq B / \lambda _ {\text {min }}\left(\Lambda^{\prime} \Lambda\right) \rightarrow 0$. Thus $\widehat{F} _ {i}$ is consistent for $F _ {i}$ as $k \rightarrow \infty$.

**Proof.**
Now consider the estimated factors

$$
    \widehat{F} _ {i}=𝑫^{-1 / 2} 𝑯^{\prime} X _ {i}=𝑫^{-1} \Lambda^{\prime} X _ {i}
$$

where for simplicity we ignore estimation error. Since $X _ {i}=\Lambda F _ {i}+u _ {i}$ and $\Lambda^{\prime} \Lambda=𝑫$ we can write this as

$$
    \widehat{F} _ {i}=F _ {i}+𝑫^{-1} \Lambda^{\prime} u _ {i} .
$$

**Note (addendum).** Mathematical completion (clarification of idealized $(𝑯, 𝑫)$ and complete spectral-norm / Chebyshev proof): In the idealized display $\widehat{F} _ {i} = 𝑫^{-1/2}𝑯^{\prime}X _ {i} = 𝑫^{-1}\Lambda^{\prime}X _ {i}$ under $\Lambda^{\prime}\Lambda = 𝑫$, $(𝑯, 𝑫)$ denotes the loading polar/singular factorization $\Lambda = 𝑯𝑫^{1/2}$ ($𝑯^{\prime}𝑯 = 𝑰 _ {r}$, $𝑫 = \Lambda^{\prime}\Lambda \gt 0$ diagonal for all $k$ large enough that $\lambda _ {\min}(\Lambda^{\prime}\Lambda) \gt 0$ by `Assumption 11.1` condition 2; note that the true leading eigenvectors $𝑯 _ {\Sigma}$ of $\Sigma = \Lambda\Lambda^{\prime} + \Psi$ satisfy $\Vert 𝑯 _ {\Sigma}𝑯 _ {\Sigma}^{\prime} - 𝑯𝑯^{\prime}\Vert \le 2B/\lambda _ {\min}(\Lambda^{\prime}\Lambda) \to 0$ by Davis–Kahan perturbation). Conditioning on $F _ {i}$ with $𝔼[u _ {i} \mid F _ {i}] = 0$ and $\mathop{\mathrm{var}}\nolimits[u _ {i} \mid F _ {i}] = \Psi$ (or treating $F _ {i}$ as fixed parameters with $𝔼[u _ {i}] = 0$ and $\mathop{\mathrm{var}}\nolimits[u _ {i}] = \Psi$), $\widehat{F} _ {i} - F _ {i} = 𝑫^{-1}\Lambda^{\prime}u _ {i}$ has mean ${0}$ and covariance $\mathop{\mathrm{var}}\nolimits[\widehat{F} _ {i} \mid F _ {i}] = 𝑫^{-1}\Lambda^{\prime}\Psi\Lambda 𝑫^{-1}$. For every unit vector $c \in ℝ^{r}$ ($\Vert c\Vert = 1$), setting $w := \Lambda 𝑫^{-1}c \in ℝ^{k}$ and applying `Result (A.15 quadratic form and trace extrema)` together with `Assumption 11.1` condition 1 gives $c^{\prime}(𝑫^{-1}\Lambda^{\prime}\Psi\Lambda 𝑫^{-1})c = w^{\prime}\Psi w \le \lambda _ {\max}(\Psi)\Vert w\Vert^{2} \le B(c^{\prime}𝑫^{-1}\Lambda^{\prime}\Lambda 𝑫^{-1}c) = B(c^{\prime}𝑫^{-1}c) \le B\lambda _ {\max}(𝑫^{-1}) = B/\lambda _ {\min}(𝑫) = B/\lambda _ {\min}(\Lambda^{\prime}\Lambda) \to 0$ as $k \to \infty$. Since $r$ is fixed, $𝔼[\Vert\widehat{F} _ {i} - F _ {i}\Vert^{2} \mid F _ {i}] = \mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{var}}\nolimits[\widehat{F} _ {i} \mid F _ {i}]) \le r\Vert\mathop{\mathrm{var}}\nolimits[\widehat{F} _ {i} \mid F _ {i}]\Vert \le rB/\lambda _ {\min}(\Lambda^{\prime}\Lambda) \to 0$, so Markov's inequality (`Result (Markov's Inequality (standard form) B.36)`) yields $ℙ(\Vert\widehat{F} _ {i} - F _ {i}\Vert \gt \varepsilon) \le \varepsilon^{-2}rB/\lambda _ {\min}(\Lambda^{\prime}\Lambda) \to 0$ for all ${\varepsilon \gt 0}$ (for the feasible PCA estimator when $(n, k) \to \infty$ jointly under strong factors, Bai (2003, Theorem 1) proves $\widetilde{F} _ {i} - 𝑯 _ {n,k}^{\prime}F _ {i} = O _ {p}(k^{-1/2} + n^{-1}){}$).

**Note.** Section 11.14 substitutes X_i = Lambda F_i + u_i and Lambda' Lambda = D into the population-analog principal-components factor formula immediately before bounding var[F_hat_i] under Assumption 11.1. As noted immediately afterward, Bai (2003) extends consistency to the feasible principal-components estimator when n, k -> infty jointly. Section 11.14 Approximate Factor Models. Source passage: Ch_11/Ch_11.md, lines 1011-1011; proof lines 999-1009; manuscript p. 326-327.

**Note (references).** (1) Bai, Jushan (2003): “Inferential theory for factor models of large dimensions,” *Econometrica*, 71,135-172. · [DOI 10.1111/1468-0262.00392](https://doi.org/10.1111/1468-0262.00392)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L3720-L3908). Also: [`result_11_14_large_k_consistency_idealized_condVar`](../../../lean/Hansen_METRICS/Ch11/RRRPrincipalComponentsAndWishart.lean#L3910-L3969)

---

[Previous part](part_04.md) · [Next part](part_06.md)
