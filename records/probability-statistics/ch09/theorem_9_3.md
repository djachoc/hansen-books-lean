[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Theorem 9.3

**Depends on:** Theorem 9.1, Definition (9.11 matrix square root), Theorem 4.19, Theorem 8.4

**Regime.** Independent centered vectors within each row with positive minimum eigenvalue of the row covariance sum and the norm-tail condition (9.6).

**Delivers.** Convergence in distribution of the covariance-normalized vector sum to the standard multivariate normal.

**Statement.**
**Theorem 9.3 Multivariate Lindeberg CLT**. Suppose that for all $n, X _ {n i} \in ℝ^{k}, i=1, \ldots, r _ {n}$, are independent but not necessarily identically distributed with expectation $𝔼\left[X _ {n i}\right]=0$ and covariance matrices $\Sigma _ {n i}=𝔼\left[X _ {n i} X _ {n i}^{\prime}\right]$. Set $\bar{\Sigma} _ {n}=\sum _ {i=1}^{n} \Sigma _ {n i}$ and $\nu _ {n}^{2}=\lambda _ {\text {min }}\left(\bar{\Sigma} _ {n}\right)$. Suppose $\nu _ {n}^{2}\gt0$ and for all ${\epsilon\gt0}$

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\nu _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[\left\Vert X _ {n i}\right\Vert^{2} \mathbb{1}\left\lbrace\left\Vert X _ {n i}\right\Vert^{2} \geq \epsilon \nu _ {n}^{2}\right\rbrace\right]=0 . \qquad (9.6)
$$

Then as $n \rightarrow \infty$

$$
    \bar{\Sigma} _ {n}^{-1 / 2} \sum _ {i=1}^{r _ {n}} X _ {n i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑰 _ {k}\right) .
$$

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\bar{\sigma} _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[X _ {n i}^{2} \mathbb{1}\left\lbrace X _ {n i}^{2} \geq \epsilon \bar{\sigma} _ {n}^{2}\right\rbrace\right]=0 . \qquad (9.1)
$$

**Proof.**
Set $\lambda \in ℝ^{k}$ with with $\lambda^{\prime} \lambda=1$ and define $U _ {n i}=\lambda _ {n}^{\prime} \bar{\Sigma}^{-1 / 2} X _ {n i}$.
The matrix $𝑨^{1 / 2}$ is called a matrix square root of $𝑨$ and is defined as a solution to $𝑨^{1 / 2} 𝑨^{1 / 2 \prime}=𝑨$.
Notice that $U _ {n i}$ are independent and has variance $\sigma _ {n i}^{2}=\lambda^{\prime} \bar{\Sigma} _ {n}^{-1 / 2} \Sigma _ {n i} \bar{\Sigma} _ {n}^{-1 / 2} \lambda$ and $\bar{\sigma} _ {n}^{2}=\sum _ {i=1}^{r _ {n}} \sigma _ {n i}^{2}=1$. It is sufficient to verify (9.1). By the Schwarz inequality (Theorem 4.19),

$$
    \begin{aligned}
    U _ {n i}^{2} & =\left(\lambda^{\prime} \bar{\Sigma} _ {n}^{-1 / 2} X _ {n i}\right)^{2} \cr
    & \leq \lambda^{\prime} \bar{\Sigma} _ {n}^{-1} \lambda\left\Vert X _ {n i}\right\Vert^{2} \cr
    & \leq \frac{\left\Vert X _ {n i}\right\Vert^{2}}{\lambda _ {\min }\left(\bar{\Sigma} _ {n}\right)} \cr
    & =\frac{\left\Vert X _ {n i}\right\Vert^{2}}{\nu _ {n}^{2}} .
    \end{aligned}
$$

Then

$$
    \begin{aligned}
    \frac{1}{\bar{\sigma} _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[U _ {n i}^{2} \mathbb{1}\left\lbrace U _ {n i}^{2} \geq \epsilon \bar{\sigma} _ {n}^{2}\right\rbrace\right] & =\sum _ {i=1}^{r _ {n}} 𝔼\left[U _ {n i}^{2} \mathbb{1}\left\lbrace U _ {n i}^{2} \geq \epsilon\right\rbrace\right] \cr
    & \leq \frac{1}{\nu _ {n}^{2}} \sum _ {i=1}^{r _ {n}} 𝔼\left[\left\Vert X _ {n i}\right\Vert^{2} \mathbb{1}\left\lbrace\left\Vert X _ {n i}\right\Vert^{2} \geq \epsilon \nu _ {n}^{2}\right\rbrace\right] \cr
    & \rightarrow 0
    \end{aligned}
$$

by (9.6). This establishes (9.1). We deduce from Theorem 9.1 that

$$
    \sum _ {i=1}^{r _ {n}} u _ {n i}=\lambda^{\prime} \bar{\Sigma} _ {n}^{-1 / 2} \sum _ {i=1}^{r _ {n}} X _ {n i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0,1)=\lambda^{\prime} Z
$$

where $Z \sim \mathrm{\nobreakspace N}\left(0, 𝑰 _ {k}\right)$. Since this holds for all $\lambda$, the conditions of Theorem 8.4 are satisfied and we deduce that

$$
    \bar{\Sigma} _ {n}^{-1 / 2} \sum _ {i=1}^{r _ {n}} X _ {n i} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑰 _ {k}\right)
$$

as stated.

**Note (printed slip).** The statement prints $\bar{\Sigma} _ n = \sum _ {i=1}^n \Sigma _ {ni}$, although the row has $r _ n$ summands and (9.6), the conclusion, and the proof all sum to $r _ n$; read $\bar{\Sigma} _ n = \sum _ {i=1}^{r _ n} \Sigma _ {ni}$.

**Note (printed slip).** In the proof, the definition of $U _ {n i}$ prints $U _ {ni} = \lambda _ n' \bar{\Sigma}^{-1/2} X _ {ni}$ (putting the subscript $n$ on $\lambda$ instead of $\bar{\Sigma}$); read $U _ {ni} = \lambda' \bar{\Sigma} _ n^{-1/2} X _ {ni}$ as used throughout the rest of the proof.

**Note (printed slip).** The projected sum uses lowercase $u _ {n i}$ for the variable defined as $U _ {n i}$.

**Note (addendum).** Mathematical completion (printed slips, non-symmetric square-root counterexample, and factor-invariant proof): Assume $𝔼\Vert X _ {ni}\Vert^{2} \lt \infty$ for all $1 \le i \le r _ {n}$ so each $\Sigma _ {ni}$ and $\bar{\Sigma} _ {n} := \sum _ {i=1}^{r _ {n}} \Sigma _ {ni}$ are finite symmetric positive semidefinite matrices (Theorem 4.21; note the statement prints upper summation index $n$ instead of $r _ {n}$ in $\bar{\Sigma} _ {n}$), with $\nu _ {n}^{2} = \lambda _ {\min}(\bar{\Sigma} _ {n}) \gt 0$ ensuring $\bar{\Sigma} _ {n} \gt 0$ (cf. Davidson (1994, Theorem 25.5) and Davidson (1994, Theorem 25.6), and `hansen_2022_econometrics :: Theorem 6.4`, whose Mahalanobis quadratic form $X _ {ni}'\bar{\Sigma} _ {n}^{-1}X _ {ni} \le \Vert X _ {ni}\Vert^{2}/\nu _ {n}^{2}$ is implied by (9.6)). In the printed proof (lines 476-505), note three minor typos ($\lambda _ {n}'\bar{\Sigma}^{-1/2}$ for $\lambda'\bar{\Sigma} _ {n}^{-1/2}$, missing transpose on $(\bar{\Sigma} _ {n}^{-1/2})'$ in $\sigma _ {ni}^{2}$, and lowercase $u _ {n i}$ for $U _ {n i}$ in line 502; restricting to $\lambda'\lambda = 1$ is exactly what Theorem 8.4 requires), plus a genuine matrix-algebra subtlety: `Definition (9.11 matrix square root)` requires only $𝑩𝑩' = \bar{\Sigma} _ {n}$ without symmetry of $𝑩 := \bar{\Sigma} _ {n}^{1/2}$, under which $\sigma _ {ni}^{2} = \mathop{\mathrm{var}}\nolimits[U _ {ni}] = \lambda'𝑩^{-1}\Sigma _ {ni}(𝑩^{-1})'\lambda$ (Theorem 4.22, summing to $\lambda'𝑩^{-1}\bar{\Sigma} _ {n}(𝑩^{-1})'\lambda = \lambda'\lambda = 1$), whereas line 483's inequality $(\lambda'𝑩^{-1}X _ {ni})^{2} \le (\lambda'\bar{\Sigma} _ {n}^{-1}\lambda)\Vert X _ {ni}\Vert^{2}$ *fails* for non-symmetric square roots: for the Cholesky factor $𝑩 = \binom{1\nobreakspace0}{2\nobreakspace1}$ of $\bar{\Sigma} _ {n} = \binom{1\nobreakspace2}{2\nobreakspace5}$ (Horn and Johnson (2012, Corollary 7.2.9)), $\lambda = (0, 1)'$, and $X _ {n i} = (-2, 1)'$, $U _ {ni}^{2} = 25 \gt 5 = (\lambda'\bar{\Sigma} _ {n}^{-1}\lambda)\Vert X _ {ni}\Vert^{2}$. Choosing the unique symmetric positive definite square root (Horn and Johnson (2012, Theorem 7.2.6)) restores $(𝑩^{-1})' = 𝑩^{-1}$ and $(𝑩^{-1})^{2} = \bar{\Sigma} _ {n}^{-1}$; more generally, for *every* factor $𝑩𝑩' = \bar{\Sigma} _ {n}$, the Schwarz inequality (Theorem 4.19) gives $U _ {ni}^{2} = (((𝑩^{-1})'\lambda)'X _ {ni})^{2} \le \lambda'(𝑩'𝑩)^{-1}\lambda\thinspace\Vert X _ {ni}\Vert^{2} \le \lambda _ {\max}((𝑩'𝑩)^{-1})\Vert X _ {ni}\Vert^{2} = \Vert X _ {ni}\Vert^{2}/\nu _ {n}^{2}$ because $𝑩'𝑩 = 𝑩^{-1}(𝑩𝑩')𝑩$ is similar to $\bar{\Sigma} _ {n}$ and shares its spectrum. From $0 \le U _ {ni}^{2} \le \Vert X _ {ni}\Vert^{2}/\nu _ {n}^{2}$, $\lbrace U _ {ni}^{2} \ge \epsilon\rbrace \subseteq \lbrace\Vert X _ {ni}\Vert^{2} \ge \epsilon\nu _ {n}^{2}\rbrace$, giving $U _ {ni}^{2}\mathbb{1}\lbrace U _ {ni}^{2} \ge \epsilon\rbrace \le \nu _ {n}^{-2}\Vert X _ {ni}\Vert^{2}\mathbb{1}\lbrace\Vert X _ {ni}\Vert^{2} \ge \epsilon\nu _ {n}^{2}\rbrace$; hence Theorem 9.1 gives $\sum _ {i=1}^{r _ {n}} U _ {ni} \xrightarrow{d} \mathrm{N}(0, 1)$ for $\Vert\lambda\Vert = 1$, rescaling by $\Vert\lambda\Vert$ (and $0 \xrightarrow{d} 0$ at $\lambda = 0$) gives $\lambda'\bar{\Sigma} _ {n}^{-1/2}\sum _ {i=1}^{r _ {n}} X _ {ni} \xrightarrow{d} \mathrm{N}(0, \Vert\lambda\Vert^{2}) \stackrel{d}{=} \lambda'Z$ (Theorem 5.15) for all $\lambda \in ℝ^{k}$, and Theorem 8.4 concludes.

**Note.** Section 9.3 Multivariate Heterogeneous CLTs. Source passage: Ch_09/Ch_09.md, lines 97-107; proof lines 476-511; manuscript p. 181.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L2080-L2124). Also: [`theorem_9_3_factor`](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L1001-L1238), [`theorem_9_3`](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L1240-L1278)
