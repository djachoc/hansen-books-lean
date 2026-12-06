<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch03.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 26 entries (26 Exercise); 26 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 3.1

**Depends on:** Definition (3.3 sample mean), Definition (3.3 moment estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.1** Let $Y$ be a random variable with $\mu=\mathbb{E}[Y]$ and $\sigma^{2}=\operatorname{var}[Y]$. Define

$$
g\left(y, \mu, \sigma^{2}\right)=\binom{y-\mu}{(y-\mu)^{2}-\sigma^{2}} .
$$

Let $\left(\widehat{\mu}, \widehat{\sigma}^{2}\right)$ be the values such that $\bar{g}_{n}\left(\widehat{\mu}, \widehat{\sigma}^{2}\right)=0$ where $\bar{g}_{n}(m, s)=n^{-1} \sum_{i=1}^{n} g\left(y_{i}, m, s\right)$. Show that $\widehat{\mu}$ and $\widehat{\sigma}^{2}$ are the sample mean and variance.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume sample size $n \ge 1$, real observations $y_{1}, \dots, y_{n} \in \mathbb{R}$ (with $\mathbb{E}[Y^{2}] < \infty$ so the population parameters $\mu = \mathbb{E}[Y]$ and $\sigma^{2} = \operatorname{var}[Y]$ in the preamble are finite), and read "sample variance" as the unadjusted plug-in moment estimator $n^{-1}\sum_{i=1}^{n}(y_{i} - \bar{y})^{2}$ of Section 3.3 rather than the $(n - 1)^{-1}$ estimator.

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1417-1423; manuscript p. 93.

---

### Exercise 3.2

**Depends on:** Theorem 3.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.2** Consider the OLS regression of the $n \times 1$ vector $\boldsymbol{Y}$ on the $n \times k$ matrix $\boldsymbol{X}$. Consider an alternative set of regressors $\boldsymbol{Z}=\boldsymbol{X} \boldsymbol{C}$, where $\boldsymbol{C}$ is a $k \times k$ non-singular matrix. Thus, each column of $\boldsymbol{Z}$ is a mixture of some of the columns of $\boldsymbol{X}$. Compare the OLS estimates and residuals from the regression of $\boldsymbol{Y}$ on $\boldsymbol{X}$ to the OLS estimates from the regression of $\boldsymbol{Y}$ on $\boldsymbol{Z}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge k \ge 1$ and full column rank $\operatorname{rank}(\boldsymbol{X}) = k$ so that $\boldsymbol{X}^{\prime}\boldsymbol{X}$ (and hence $\boldsymbol{Z}^{\prime}\boldsymbol{Z}$) is nonsingular and both OLS coefficient vectors are uniquely defined.

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1425-1425; manuscript p. 93-94.

---

### Exercise 3.3

**Depends on:** Definition (3.10 stacked regression model), Definition (3.8 fitted value and residual)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.3** Using matrix algebra, show $\boldsymbol{X}^{\prime} \widehat{\boldsymbol{e}}=0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge k \ge 1$ and $\operatorname{rank}(\boldsymbol{X}) = k$ so $\widehat{\beta} = (\boldsymbol{X}^{\prime}\boldsymbol{X})^{-1}\boldsymbol{X}^{\prime}\boldsymbol{Y}$ in `Theorem 3.2` is well-defined (more generally, $\widehat{\beta}$ may be any solution of the normal equations $\boldsymbol{X}^{\prime}\boldsymbol{X}\widehat{\beta} = \boldsymbol{X}^{\prime}\boldsymbol{Y}$).

**Note.** Asks for the residual orthogonality identity stated in Theorem 3.2. Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1427-1427; manuscript p. 94.

---

### Exercise 3.4

**Depends on:** Result (3.8 residual orthogonality and zero mean)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.4** Let $\widehat{\boldsymbol{e}}$ be the OLS residual from a regression of $\boldsymbol{Y}$ on $\boldsymbol{X}=\left[\boldsymbol{X}_{1} \boldsymbol{X}_{2}\right]$. Find $\boldsymbol{X}_{2}^{\prime} \widehat{\boldsymbol{e}}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume conformal dimensions $\boldsymbol{Y} \in \mathbb{R}^{n}$, $\boldsymbol{X}_{1} \in \mathbb{R}^{n \times k_{1}}$, and $\boldsymbol{X}_{2} \in \mathbb{R}^{n \times k_{2}}$ with $k_{1}, k_{2} \ge 1$, $n \ge k_{1} + k_{2}$, and $\operatorname{rank}(\boldsymbol{X}) = k_{1} + k_{2}$.

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1429-1429; manuscript p. 94.

---

### Exercise 3.5

**Depends on:** Result (3.8 residual orthogonality and zero mean), Theorem 3.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.5** Let $\widehat{\boldsymbol{e}}$ be the OLS residual from a regression of $\boldsymbol{Y}$ on $\boldsymbol{X}$. Find the OLS coefficient from a regression of $\widehat{\boldsymbol{e}}$ on $\boldsymbol{X}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge k \ge 1$ and $\operatorname{rank}(\boldsymbol{X}) = k$ so that $(\boldsymbol{X}^{\prime}\boldsymbol{X})^{-1}$ exists and the OLS coefficient vector in both regressions is uniquely defined.

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1431-1431; manuscript p. 94.

---

### Exercise 3.6

**Depends on:** Theorem 3.2, Definition (3.11 projection and hat matrix)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.6** Let $\widehat{\boldsymbol{Y}}=\boldsymbol{X}\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} \boldsymbol{X}^{\prime} \boldsymbol{Y}$. Find the OLS coefficient from a regression of $\widehat{\boldsymbol{Y}}$ on $\boldsymbol{X}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge k \ge 1$ and $\operatorname{rank}(\boldsymbol{X}) = k$ so that $(\boldsymbol{X}^{\prime}\boldsymbol{X})^{-1}$ exists.

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1433-1433; manuscript p. 94.

---

### Exercise 3.7

**Depends on:** Definition (3.11 projection and hat matrix), Definition (3.12 annihilator matrix)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.7** Show that if $\boldsymbol{X}=\left[\boldsymbol{X}_{1} \boldsymbol{X}_{2}\right]$ then $\boldsymbol{P} \boldsymbol{X}_{1}=\boldsymbol{X}_{1}$ and $\boldsymbol{M} \boldsymbol{X}_{1}=0$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\boldsymbol{X}_{1} \in \mathbb{R}^{n \times k_{1}}$ and $\boldsymbol{X}_{2} \in \mathbb{R}^{n \times k_{2}}$ ($k_{1}, k_{2} \ge 1$, $k := k_{1} + k_{2} \le n$) with $\operatorname{rank}(\boldsymbol{X}) = k$ so $\boldsymbol{P} = \boldsymbol{X}(\boldsymbol{X}^{\prime}\boldsymbol{X})^{-1}\boldsymbol{X}^{\prime}$ and $\boldsymbol{M} = \boldsymbol{I}_{n} - \boldsymbol{P}$ are well-defined.

**Note.** Asks for the submatrix identities illustrated in Sections 3.11 and 3.12. Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1435-1435; manuscript p. 94.

---

### Exercise 3.8

**Depends on:** Definition (3.12 annihilator matrix)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.8** Show that $\boldsymbol{M}$ is idempotent: $\boldsymbol{M} \boldsymbol{M}=\boldsymbol{M}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge k \ge 1$ and $\operatorname{rank}(\boldsymbol{X}) = k$ so $\boldsymbol{M} = \boldsymbol{I}_{n} - \boldsymbol{X}(\boldsymbol{X}^{\prime}\boldsymbol{X})^{-1}\boldsymbol{X}^{\prime}$ is well-defined.

**Note.** Asks for the idempotence of the annihilator stated in Section 3.12. Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1437-1437; manuscript p. 94.

---

### Exercise 3.9

**Depends on:** Definition (3.12 annihilator matrix), Theorem 3.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.9** Show that $\operatorname{tr} \boldsymbol{M}=n-k$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\boldsymbol{X} \in \mathbb{R}^{n \times k}$ ($n \ge k \ge 1$) has full column rank $\operatorname{rank}(\boldsymbol{X}) = k$ so that $\boldsymbol{P} = \boldsymbol{X}(\boldsymbol{X}^{\prime}\boldsymbol{X})^{-1}\boldsymbol{X}^{\prime}$ and $\boldsymbol{M} = \boldsymbol{I}_{n} - \boldsymbol{P}$ are well-defined.

**Note.** Asks for the trace formula in the Section 3.12 annihilator result. Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1439-1439; manuscript p. 94.

---

### Exercise 3.10

**Depends on:** Definition (3.11 projection and hat matrix), Definition (3.16 partitioned regression model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.10** Show that if $\boldsymbol{X}=\left[\boldsymbol{X}_{1} \boldsymbol{X}_{2}\right]$ and $\boldsymbol{X}_{1}^{\prime} \boldsymbol{X}_{2}=0$ then $\boldsymbol{P}=\boldsymbol{P}_{1}+\boldsymbol{P}_{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\boldsymbol{X}_{1} \in \mathbb{R}^{n \times k_{1}}$ and $\boldsymbol{X}_{2} \in \mathbb{R}^{n \times k_{2}}$ ($k_{1}, k_{2} \ge 1$, $n \ge k_{1} + k_{2}$) have full column ranks $\operatorname{rank}(\boldsymbol{X}_{1}) = k_{1}$ and $\operatorname{rank}(\boldsymbol{X}_{2}) = k_{2}$ so that $\boldsymbol{P}_{1} = \boldsymbol{X}_{1}(\boldsymbol{X}_{1}^{\prime}\boldsymbol{X}_{1})^{-1}\boldsymbol{X}_{1}^{\prime}$, $\boldsymbol{P}_{2} = \boldsymbol{X}_{2}(\boldsymbol{X}_{2}^{\prime}\boldsymbol{X}_{2})^{-1}\boldsymbol{X}_{2}^{\prime}$, and $\boldsymbol{P} = \boldsymbol{X}(\boldsymbol{X}^{\prime}\boldsymbol{X})^{-1}\boldsymbol{X}^{\prime}$ exist.

**Note.** The subscript on each projection denotes the projection onto the columns of the corresponding regressor block. Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1441-1441; manuscript p. 94.

---

### Exercise 3.11

**Depends on:** Result (3.8 residual orthogonality and zero mean), Definition (3.3 sample mean), Definition (3.8 fitted value and residual)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.11** Show that when $\boldsymbol{X}$ contains a constant, $n^{-1} \sum_{i=1}^{n} \widehat{Y}_{i}=\bar{Y}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge k \ge 1$ and $\operatorname{rank}(\boldsymbol{X}) = k$ (or more generally that $\widehat{\beta}$ solves the normal equations $\boldsymbol{X}^{\prime}\boldsymbol{X}\widehat{\beta} = \boldsymbol{X}^{\prime}\boldsymbol{Y}$).

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1443-1443; manuscript p. 94.

---

### Exercise 3.12

**Depends on:** Definition 3.1, Result (3.24 collinearity and nonuniqueness)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.12** A dummy variable takes on only the values 0 and 1. It is used for categorical variables. Let $\boldsymbol{D}_{1}$ and $\boldsymbol{D}_{2}$ be vectors of 1's and 0's, with the $i^{th}$ element of $\boldsymbol{D}_{1}$ equaling 1 and that of $\boldsymbol{D}_{2}$ equaling 0 if the person is a man, and the reverse if the person is a woman. Suppose that there are $n_{1}$ men and $n_{2}$ women in the sample. Consider fitting the following three equations by OLS

$$
\begin{aligned}
& \boldsymbol{Y}=\mu+\boldsymbol{D}_{1} \alpha_{1}+\boldsymbol{D}_{2} \alpha_{2}+\boldsymbol{e}  \tag{3.52}
\end{aligned}
$$

$$
\begin{aligned}
& \boldsymbol{Y}=\boldsymbol{D}_{1} \alpha_{1}+\boldsymbol{D}_{2} \alpha_{2}+\boldsymbol{e}  \tag{3.53}
\end{aligned}
$$

$$
\begin{aligned}
& \boldsymbol{Y}=\mu+\boldsymbol{D}_{1} \phi+\boldsymbol{e} \tag{3.54}
\end{aligned}
$$

Can all three equations (3.52), (3.53), and (3.54) be estimated by OLS? Explain if not.

(a) Compare regressions (3.53) and (3.54). Is one more general than the other? Explain the relationship between the parameters in (3.53) and (3.54).

(b) Compute $\mathbf{1}_{n}^{\prime} \boldsymbol{D}_{1}$ and $\mathbf{1}_{n}^{\prime} \boldsymbol{D}_{2}$, where $\mathbf{1}_{n}$ is an $n \times 1$ vector of ones.

**Note (addendum).** Mathematical completion (problem hypotheses): In the stacked vector equations (3.52) and (3.54), read the scalar intercept $\mu$ as $\mathbf{1}_{n}\mu$, assume the two categories partition the entire sample ($n = n_{1} + n_{2}$), and assume both subsamples are non-empty ($n_{1} \ge 1$ and $n_{2} \ge 1$; if $n_{1} = 0$ or $n_{2} = 0$, none of the three regressor matrices has full column rank).

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1445-1469; manuscript p. 94.

---

### Exercise 3.13

**Depends on:** Exercise 3.12, Definition (3.3 sample mean), Theorem 3.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.13** Let $\boldsymbol{D}_{1}$ and $\boldsymbol{D}_{2}$ be defined as in the previous exercise.

(a) In the OLS regression
$$
\boldsymbol{Y}=\boldsymbol{D}_{1} \widehat{\gamma}_{1}+\boldsymbol{D}_{2} \widehat{\gamma}_{2}+\widehat{\boldsymbol{u}},
$$
show that $\widehat{\gamma}_{1}$ is the sample mean of the dependent variable among the men of the sample $\left(\bar{Y}_{1}\right)$, and that $\widehat{\gamma}_{2}$ is the sample mean among the women $\left(\bar{Y}_{2}\right)$.

(b) Let $\boldsymbol{X}(n \times k)$ be an additional matrix of regressors. Describe in words the transformations
$$
\begin{aligned}
& \boldsymbol{Y}^{*}=\boldsymbol{Y}-\boldsymbol{D}_{1} \bar{Y}_{1}-\boldsymbol{D}_{2} \bar{Y}_{2} \\
& \boldsymbol{X}^{*}=\boldsymbol{X}-\boldsymbol{D}_{1} \bar{X}_{1}^{\prime}-\boldsymbol{D}_{2} \bar{X}_{2}^{\prime}
\end{aligned}
$$
where $\bar{X}_{1}$ and $\bar{X}_{2}$ are the $k \times 1$ means of the regressors for men and women, respectively.

(c) Compare $\widetilde{\beta}$ from the OLS regression
$$
\boldsymbol{Y}^{*}=\boldsymbol{X}^{*} \widetilde{\boldsymbol{\beta}}+\widetilde{\boldsymbol{e}}
$$
with $\widehat{\beta}$ from the OLS regression
$$
\boldsymbol{Y}=\boldsymbol{D}_{1} \widehat{\alpha}_{1}+\boldsymbol{D}_{2} \widehat{\alpha}_{2}+\boldsymbol{X} \widehat{\boldsymbol{\beta}}+\widehat{\boldsymbol{e}} .
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n = n_{1} + n_{2}$ with $n_{1} \ge 1$ and $n_{2} \ge 1$ so the group means $\bar{Y}_{1}, \bar{Y}_{2}, \bar{X}_{1}, \bar{X}_{2}$ in parts (a)–(b) are well-defined, and in part (c) additionally assume $n \ge k + 2$ and $\operatorname{rank}([\boldsymbol{D}_{1}\;\boldsymbol{D}_{2}\;\boldsymbol{X}]) = k + 2$ (equivalently $\operatorname{rank}(\boldsymbol{X}^{*}) = k$) so both $\widetilde{\beta}$ and $\widehat{\beta}$ exist uniquely.

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1471-1495; manuscript p. 94-95.

---

### Exercise 3.14

**Depends on:** Theorem 3.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.14** Let $\widehat{\beta}_{n}=\left(\boldsymbol{X}_{n}^{\prime} \boldsymbol{X}_{n}\right)^{-1} \boldsymbol{X}_{n}^{\prime} \boldsymbol{Y}_{n}$ denote the OLS estimate when $\boldsymbol{Y}_{n}$ is $n \times 1$ and $\boldsymbol{X}_{n}$ is $n \times k$. A new observation $\left(Y_{n+1}, X_{n+1}\right)$ becomes available. Prove that the OLS estimate computed using this additional observation is

$$
\widehat{\beta}_{n+1}=\widehat{\beta}_{n}+\frac{1}{1+X_{n+1}^{\prime}\left(\boldsymbol{X}_{n}^{\prime} \boldsymbol{X}_{n}\right)^{-1} X_{n+1}}\left(\boldsymbol{X}_{n}^{\prime} \boldsymbol{X}_{n}\right)^{-1} X_{n+1}\left(Y_{n+1}-X_{n+1}^{\prime} \widehat{\beta}_{n}\right) .
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge k \ge 1$ and $\operatorname{rank}(\boldsymbol{X}_{n}) = k$ so $\boldsymbol{X}_{n}^{\prime}\boldsymbol{X}_{n} > 0$ (which automatically implies $\boldsymbol{X}_{n+1}^{\prime}\boldsymbol{X}_{n+1} = \boldsymbol{X}_{n}^{\prime}\boldsymbol{X}_{n} + X_{n+1}X_{n+1}^{\prime} > 0$ and $1 + X_{n+1}^{\prime}(\boldsymbol{X}_{n}^{\prime}\boldsymbol{X}_{n})^{-1}X_{n+1} \ge 1 > 0$).

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1497-1501; manuscript p. 95.

---

### Exercise 3.15

**Depends on:** Definition (3.14 coefficient of determination), Result (3.14 analysis of variance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.15** Prove that $R^{2}$ is the square of the sample correlation between $\boldsymbol{Y}$ and $\widehat{\boldsymbol{Y}}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 2$, $\operatorname{rank}(\boldsymbol{X}) = k$, $\mathbf{1}_{n} \in \operatorname{col}(\boldsymbol{X})$ (e.g., $\boldsymbol{X}$ contains a constant, as in Section 3.14), and strictly positive sample variances $\sum_{i=1}^{n}(Y_{i} - \bar{Y})^{2} > 0$ and $\sum_{i=1}^{n}(\widehat{Y}_{i} - \bar{\widehat{Y}})^{2} > 0$ so that both $R^{2}$ and the sample correlation between $\boldsymbol{Y}$ and $\widehat{\boldsymbol{Y}}$ have nonzero denominators (when $\widehat{\boldsymbol{Y}} = \mathbf{1}_{n}\bar{Y}$ is constant, $R^{2} = 0$ whereas the sample correlation is $0/0$ undefined).

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1503-1503; manuscript p. 95.

---

### Exercise 3.16

**Depends on:** Definition (3.14 coefficient of determination), Definition 3.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.16** Consider two least squares regressions

$$
\boldsymbol{Y}=\boldsymbol{X}_{1} \widetilde{\beta}_{1}+\widetilde{\boldsymbol{e}}
$$

and

$$
\boldsymbol{Y}=\boldsymbol{X}_{1} \widehat{\beta}_{1}+\boldsymbol{X}_{2} \widehat{\beta}_{2}+\widehat{\boldsymbol{e}} .
$$

Let $R_{1}^{2}$ and $R_{2}^{2}$ be the $R$-squared from the two regressions. Show that $R_{2}^{2} \geq R_{1}^{2}$. Is there a case (explain) when there is equality $R_{2}^{2}=R_{1}^{2}$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\boldsymbol{X}_{1} \in \mathbb{R}^{n \times k_{1}}$ and $\boldsymbol{X}_{2} \in \mathbb{R}^{n \times k_{2}}$ ($k_{1}, k_{2} \ge 1$, $n \ge k_{1} + k_{2}$) with $\operatorname{rank}([\boldsymbol{X}_{1}\;\boldsymbol{X}_{2}]) = k_{1} + k_{2}$, $\sum_{i=1}^{n}(Y_{i} - \bar{Y})^{2} > 0$ so $R_{1}^{2}$ and $R_{2}^{2}$ are defined, and $\mathbf{1}_{n} \in \operatorname{col}(\boldsymbol{X}_{1})$ so the two centered expressions in `Definition (3.14 coefficient of determination)` coincide in both regressions.

**Note.** Asks for a proof of the monotonicity of R-squared in nested regressions and for its equality case. Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1505-1517; manuscript p. 95.

---

### Exercise 3.17

**Depends on:** Definition (3.20 sample mean squared prediction error), Definition (3.13 moment estimator of error variance), Theorem 3.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.17** For $\widetilde{\sigma}^{2}$ defined in (3.46), show that $\widetilde{\sigma}^{2} \geq \widehat{\sigma}^{2}$. Is equality possible?

**Referenced equations:**

$$
\widetilde{\sigma}^{2}=\frac{1}{n} \sum_{i=1}^{n} \widetilde{e}_{i}^{2}=\frac{1}{n} \sum_{i=1}^{n}\left(1-h_{i i}\right)^{-2} \widehat{e}_{i}^{2} . \tag{3.46}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n > k \ge 1$, $\operatorname{rank}(\boldsymbol{X}) = k$, and $\max_{1 \le i \le n} h_{ii} < 1$ so that $\widetilde{\sigma}^{2}$ in (3.46) and $\widehat{\sigma}^{2}$ in (3.26) are both well-defined.

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1519-1519; manuscript p. 95.

---

### Exercise 3.18

**Depends on:** Theorem 3.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.18** For which observations will $\widehat{\beta}_{(-i)}=\widehat{\beta}$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n > k \ge 1$, $\operatorname{rank}(\boldsymbol{X}) = k$, and $h_{ii} < 1$ (equivalently $\operatorname{rank}(\boldsymbol{X}_{(-i)}) = k$) so that both $\widehat{\beta}$ and $\widehat{\beta}_{(-i)}$ are uniquely defined.

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1521-1521; manuscript p. 95.

---

### Exercise 3.19

**Depends on:** Result (3.5 intercept-only least squares), Definition (3.20 leave-one-out prediction and residual)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.19** For the intercept-only model $Y_{i}=\beta+e_{i}$, show that the leave-one-out prediction error is

$$
\widetilde{e}_{i}=\left(\frac{n}{n-1}\right)\left(Y_{i}-\bar{Y}\right) .
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume sample size $n \ge 2$ so that deleting observation $i$ leaves a non-empty sample of $n - 1 \ge 1$ observations and $n/(n - 1)$ is finite.

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1523-1527; manuscript p. 95.

---

### Exercise 3.20

**Depends on:** Definition (3.20 leave-one-out regression estimator), Definition (3.13 moment estimator of error variance), Theorem 3.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.20** Define the leave-one-out estimator of $\sigma^{2}$,

$$
\widehat{\sigma}_{(-i)}^{2}=\frac{1}{n-1} \sum_{j \neq i}\left(Y_{j}-X_{j}^{\prime} \widehat{\beta}_{(-i)}\right)^{2} .
$$

This is the estimator obtained from the sample with observation $i$ omitted. Show that

$$
\widehat{\sigma}_{(-i)}^{2}=\frac{n}{n-1} \widehat{\sigma}^{2}-\frac{\widehat{e}_{i}^{2}}{(n-1)\left(1-h_{i i}\right)} .
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n > k \ge 1$ (hence $n - 1 \ge 1$), $\operatorname{rank}(\boldsymbol{X}) = k$, and $h_{ii} < 1$ so that $\widehat{\beta}_{(-i)}$, $\widehat{\sigma}_{(-i)}^{2}$, and $(1 - h_{ii})^{-1}$ are all well-defined.

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1529-1539; manuscript p. 95.

---

### Exercise 3.21

**Depends on:** Theorem 3.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.21** Consider the least squares regression estimators

$$
Y_{i}=X_{1 i} \widehat{\beta}_{1}+X_{2 i} \widehat{\beta}_{2}+\widehat{e}_{i}
$$

and the "one regressor at a time" regression estimators

$$
Y_{i}=X_{1 i} \widetilde{\beta}_{1}+\widetilde{e}_{1 i}, \quad Y_{i}=X_{2 i} \widetilde{\beta}_{2}+\widetilde{e}_{2 i}
$$

Under what condition does $\widetilde{\beta}_{1}=\widehat{\beta}_{1}$ and $\widetilde{\beta}_{2}=\widehat{\beta}_{2}$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge 2$ and $\operatorname{rank}([X_{1}\;X_{2}]) = 2$ (which also ensures $\sum_{i=1}^{n} X_{1i}^{2} > 0$ and $\sum_{i=1}^{n} X_{2i}^{2} > 0$) so $(\widehat{\beta}_{1}, \widehat{\beta}_{2})$, $\widetilde{\beta}_{1}$, and $\widetilde{\beta}_{2}$ exist uniquely, and interpret the question either for all outcome vectors $\boldsymbol{Y} \in \mathbb{R}^{n}$ (design condition) or for a given $(\boldsymbol{Y}, \boldsymbol{X})$.

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1541-1553; manuscript p. 95.

---

### Exercise 3.22

**Depends on:** Theorem 3.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.22** You estimate a least squares regression

$$
Y_{i}=X_{1 i}^{\prime} \widetilde{\beta}_{1}+\widetilde{u}_{i}
$$

and then regress the residuals on another set of regressors

$$
\widetilde{u}_{i}=X_{2 i}^{\prime} \widetilde{\beta}_{2}+\widetilde{e}_{i}
$$

Does this second regression give you the same estimated coefficients as from estimation of a least squares regression on both set of regressors?

$$
Y_{i}=X_{1 i}^{\prime} \widehat{\beta}_{1}+X_{2 i}^{\prime} \widehat{\beta}_{2}+\widehat{e}_{i}
$$

In other words, is it true that $\widetilde{\beta}_{2}=\widehat{\beta}_{2}$ ? Explain your reasoning.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge k_{1} + k_{2}$ ($k_{1}, k_{2} \ge 1$) and $\operatorname{rank}([\boldsymbol{X}_{1}\;\boldsymbol{X}_{2}]) = k_{1} + k_{2}$ (which implies $\operatorname{rank}(\boldsymbol{X}_{1}) = k_{1}$ and $\operatorname{rank}(\boldsymbol{X}_{2}) = k_{2}$) so that $\widetilde{\beta}_{1}$, $\widetilde{\beta}_{2}$, and $(\widehat{\beta}_{1}, \widehat{\beta}_{2})$ are all uniquely defined.

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1555-1573; manuscript p. 96.

---

### Exercise 3.23

**Depends on:** Theorem 3.2, Definition (3.13 moment estimator of error variance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.23** The data matrix is $(\boldsymbol{Y}, \boldsymbol{X})$ with $\boldsymbol{X}=\left[\boldsymbol{X}_{1}, \boldsymbol{X}_{2}\right]$, and consider the transformed regressor matrix $\boldsymbol{Z}=\left[\boldsymbol{X}_{1}, \boldsymbol{X}_{2}-\boldsymbol{X}_{1}\right]$. Suppose you do a least squares regression of $\boldsymbol{Y}$ on $\boldsymbol{X}$, and a least squares regression of $\boldsymbol{Y}$ on $\boldsymbol{Z}$. Let $\widehat{\sigma}^{2}$ and $\widetilde{\sigma}^{2}$ denote the residual variance estimates from the two regressions. Give a formula relating $\widehat{\sigma}^{2}$ and $\widetilde{\sigma}^{2}$ ? (Explain your reasoning.)

**Note (addendum).** Mathematical completion (problem hypotheses): For the matrix difference $\boldsymbol{X}_{2} - \boldsymbol{X}_{1}$ in $\boldsymbol{Z} = [\boldsymbol{X}_{1}, \boldsymbol{X}_{2} - \boldsymbol{X}_{1}]$ to be conformable (`Definition (A.3 matrix addition)`), assume $\boldsymbol{X}_{1}$ and $\boldsymbol{X}_{2}$ have the **same** column dimension $m \ge 1$ ($\boldsymbol{X}_{1}, \boldsymbol{X}_{2} \in \mathbb{R}^{n \times m}$ with $n \ge 2m$ and $\operatorname{rank}([\boldsymbol{X}_{1}, \boldsymbol{X}_{2}]) = 2m$).

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1575-1575; manuscript p. 96.

---

### Exercise 3.24

**Depends on:** Definition (3.22 CPS estimation sample), Example (3.21 influential wage observation), Definition (3.14 coefficient of determination), Theorem 3.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.24** Use the `cps09mar` data set described in Section 3.22 and available on the textbook website. Take the sub-sample used for equation (3.49) (see Section 3.25) for data construction)

(a) Estimate equation (3.49) and compute the equation $R^{2}$ and sum of squared errors.

(b) Re-estimate the slope on education using the residual regression approach. Regress log(wage) on experience and its square, regress education on experience and its square, and the residuals on the residuals. Report the estimates from this final regression, along with the equation $R^{2}$ and sum of squared errors. Does the slope coefficient equal the value in (3.49)? Explain.

(c) Are the $R^{2}$ and sum-of-squared errors from parts (a) and (b) equal? Explain.

**Referenced equations:**

$$
\widehat{\log (\textit{wage})}=0.144 \textit{education}+0.043 \textit{experience}-0.095 \textit{experience}^{2} / 100+0.531 . \tag{3.49}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): In part (b), include an intercept alongside *experience* and *experience*$^{2}/100$ in both first-step auxiliary regressions so the projected-out regressor block $\boldsymbol{X}_{1}$ matches the controls (including constant) of (3.49).

**Note.** The restricted sample for (3.49) is described in Section 3.21. The Section 3.25 programs illustrate the earlier, unrestricted subsample. Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1577-1583; manuscript p. 96.

---

### Exercise 3.25

**Depends on:** Exercise 3.24, Result (3.8 residual orthogonality and zero mean), Result (3.14 analysis of variance)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.25** Estimate equation (3.49) as in part (a) of the previous question. Let $\widehat{e}_{i}$ be the OLS residual, $\widehat{Y}_{i}$ the predicted value from the regression, $X_{1 i}$ be education and $X_{2 i}$ be experience. Numerically calculate the following:

(a) $\sum_{i=1}^{n} \widehat{e}_{i}$

(b) $\sum_{i=1}^{n} X_{1 i} \widehat{e}_{i}$

(c) $\sum_{i=1}^{n} X_{2 i} \widehat{e}_{i}$

(d) $\sum_{i=1}^{n} X_{1 i}^{2} \widehat{e}_{i}$

(e) $\sum_{i=1}^{n} X_{2 i}^{2} \widehat{e}_{i}$

(f) $\sum_{i=1}^{n} \widehat{Y}_{i} \widehat{e}_{i}$

(g) $\sum_{i=1}^{n} \widehat{e}_{i}^{2}$

Are these calculations consistent with the theoretical properties of OLS? Explain.

**Referenced equations:**

$$
\widehat{\log (\textit{wage})}=0.144 \textit{education}+0.043 \textit{experience}-0.095 \textit{experience}^{2} / 100+0.531 . \tag{3.49}
$$

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1585-1601; manuscript p. 96.

---

### Exercise 3.26

**Depends on:** Definition (3.22 CPS estimation sample), Definition 3.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 3.26** Use the `cps09mar` data set.

(a) Estimate a log wage regression for the subsample of white male Hispanics. In addition to education, experience, and its square, include a set of binary variables for regions and marital status. For regions, create dummy variables for Northeast, South, and West so that Midwest is the excluded group. For marital status, create variables for married, widowed or divorced, and separated, so that single (never married) is the excluded group.

(b) Repeat using a different econometric package. Compare your results. Do they agree?

**Note.** Section 3.26 Exercises. Source passage: Ch_03/Ch_03.md, lines 1603-1607; manuscript p. 96-97.
