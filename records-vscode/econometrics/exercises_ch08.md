<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch08.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 22 entries (22 Exercise); 22 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 8.1

**Depends on:** Definition (8.2 constrained least squares)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.1** In the model $Y=X_{1}^{\prime} \beta_{1}+X_{2}^{\prime} \beta_{2}+e$, show directly from definition (8.3) that the CLS estimator of $\beta=\left(\beta_{1}, \beta_{2}\right)$ subject to the constraint that $\beta_{2}=0$ is the OLS regression of $Y$ on $X_{1}$.

**Referenced equations:**

$$
\widetilde{\beta}_{\mathrm{cls}}=\underset{\boldsymbol{R}^{\prime} \beta=\boldsymbol{c}}{\operatorname{argmin}} \operatorname{SSE}(\beta) \tag{8.3}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): For the constrained minimizer in (8.3) and the OLS regression of $Y$ on $X_{1}$ to be uniquely defined, assume $n \ge k_{1}$ and that the retained sample regressor matrix $\boldsymbol{X}_{1} = (X_{11}, \dots, X_{1n})^{\prime} \in \mathbb{R}^{n \times k_{1}}$ has full column rank $\operatorname{rank}(\boldsymbol{X}_{1}) = k_{1}$ ($\sum_{i=1}^{n}X_{1i}X_{1i}^{\prime} > 0$), reading $\beta = (\beta_{1}^{\prime}, \beta_{2}^{\prime})^{\prime}$ as stacked column subvectors.

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1126-1126; manuscript p. 218.

---

### Exercise 8.2

**Depends on:** Definition (8.2 constrained least squares)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.2** In the model $Y=X_{1}^{\prime} \beta_{1}+X_{2}^{\prime} \beta_{2}+e$, show directly from definition (8.3) that the CLS estimator of $\beta=\left(\beta_{1}, \beta_{2}\right)$ subject to the constraint $\beta_{1}=\boldsymbol{c}$ (where $\boldsymbol{c}$ is some given vector) is OLS of $Y-X_{1}^{\prime} \boldsymbol{c}$ on $X_{2}$.

**Referenced equations:**

$$
\widetilde{\beta}_{\mathrm{cls}}=\underset{\boldsymbol{R}^{\prime} \beta=\boldsymbol{c}}{\operatorname{argmin}} \operatorname{SSE}(\beta) \tag{8.3}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\beta = (\beta_{1}^{\prime}, \beta_{2}^{\prime})^{\prime} \in \mathbb{R}^{k_{1}+k_{2}}$, $\boldsymbol{c} \in \mathbb{R}^{k_{1}}$, $n \ge k_{2}$, and that the unrestricted regressor block $\boldsymbol{X}_{2} = (X_{21}, \dots, X_{2n})^{\prime} \in \mathbb{R}^{n \times k_{2}}$ has full column rank $\operatorname{rank}(\boldsymbol{X}_{2}) = k_{2}$ ($\sum_{i=1}^{n}X_{2i}X_{2i}^{\prime} > 0$) so both the CLS minimizer and the stated OLS estimator are uniquely defined.

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1128-1128; manuscript p. 218.

---

### Exercise 8.3

**Depends on:** Definition (8.2 constrained least squares)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.3** In the model $Y=X_{1}^{\prime} \beta_{1}+X_{2}^{\prime} \beta_{2}+e$, with $\beta_{1}$ and $\beta_{2}$ each $k \times 1$, find the CLS estimator of $\beta=\left(\beta_{1}, \beta_{2}\right)$ subject to the constraint that $\beta_{1}=-\beta_{2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Reading $\beta = (\beta_{1}^{\prime}, \beta_{2}^{\prime})^{\prime} \in \mathbb{R}^{2k}$, uniqueness of the CLS estimator requires $\ker(\boldsymbol{X}) \cap \{(\beta_{1}^{\prime}, \beta_{2}^{\prime})^{\prime} \in \mathbb{R}^{2k} : \beta_{1} + \beta_{2} = 0\} = \{0\}$ (with $n \ge k$), for which full column rank $\operatorname{rank}(\boldsymbol{X}) = 2k$ ($n \ge 2k$) of the stacked design $\boldsymbol{X} = [\boldsymbol{X}_{1}, \boldsymbol{X}_{2}]$ is sufficient (and required if invoking the general formula (8.8)).

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1130-1130; manuscript p. 218.

---

### Exercise 8.4

**Depends on:** Definition (8.2 constrained least squares), Definition (8.8 efficient minimum distance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.4** In the linear projection model $Y=\alpha+X^{\prime} \beta+e$ consider the restriction $\beta=0$.

(a) Find the CLS estimator of $\alpha$ under the restriction $\beta=0$.

(b) Find an expression for the efficient minimum distance estimator of $\alpha$ under the restriction $\beta=0$.

**Note (addendum).** Mathematical completion (problem hypotheses): In the unrestricted linear projection with intercept, both $\mathbb{E}[e] = 0$ and $\mathbb{E}[Xe] = 0$ hold ($X \in \mathbb{R}^{k}$). Part (a) requires $n \ge 1$, while part (b) additionally requires $n > k + 1$, full column rank $k + 1$ of the sample design matrix with rows $(1, X_{i}^{\prime})$, and nonsingularity of the estimated $k \times k$ slope covariance block $\widehat{\boldsymbol{V}}_{\beta\beta} > 0$ in a covariance estimator $\widehat{\boldsymbol{V}}$ for $(\widehat{\alpha}, \widehat{\beta}^{\prime})^{\prime}$ (insured w.p.a. 1 under i.i.d. sampling with finite fourth moments and $\mathbb{E}[(X - \mathbb{E}[X])(X - \mathbb{E}[X])^{\prime}e^{2}] > 0$).

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1132-1136; manuscript p. 218.

---

### Exercise 8.5

**Depends on:** Result (8.2 closed-form CLS estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.5** Verify that for $\widetilde{\beta}_{\text {cls }}$ defined in (8.8) that $\boldsymbol{R}^{\prime} \widetilde{\beta}_{\mathrm{cls}}=\boldsymbol{c}$.

**Referenced equations:**

$$
\widetilde{\beta}_{\mathrm{cls}}=\widehat{\beta}_{\mathrm{ols}}-\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} \boldsymbol{R}\left[\boldsymbol{R}^{\prime}\left(\boldsymbol{X}^{\prime} \boldsymbol{X}\right)^{-1} \boldsymbol{R}\right]^{-1}\left(\boldsymbol{R}^{\prime} \widehat{\beta}_{\mathrm{ols}}-\boldsymbol{c}\right) . \tag{8.8}
$$

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1138-1138; manuscript p. 218.

---

### Exercise 8.6

**Depends on:** Definition (8.2 constrained least squares), Definition (8.2 CLS residuals)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.6** Prove Theorem 8.1.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge k \ge 1$, $\operatorname{rank}(\boldsymbol{X}) = k$ ($\boldsymbol{X}^{\prime}\boldsymbol{X} > 0$), $\boldsymbol{R} \in \mathbb{R}^{k \times q}$ with $\operatorname{rank}(\boldsymbol{R}) = q \le k$, and—for parts 1–3 of `Theorem 8.1`—the linear error representation $\boldsymbol{Y} = \boldsymbol{X}\beta + \boldsymbol{e}$ at a vector $\beta \in \mathbb{R}^{k}$ satisfying the constraint $\boldsymbol{R}^{\prime}\beta = \boldsymbol{c}$ in (8.1).

**Note.** Asks for a proof of Theorem 8.1. Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1140-1140; manuscript p. 218.

---

### Exercise 8.7

**Depends on:** Theorem 8.1, Definition (8.1 linear constraints)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.7** Prove Theorem 8.2, that is, $\mathbb{E}\left[\widetilde{\beta}_{\mathrm{cls}} \mid \boldsymbol{X}\right]=\beta$, under the assumptions of the linear regression regression model and (8.1).

**Referenced equations:**

$$
\boldsymbol{R}^{\prime} \beta=\boldsymbol{c} \tag{8.1}
$$

**Hint (unverified, from source exercise, not a proof):**
(Hint: Use Theorem 8.1.)

**Note.** Asks for a proof of Theorem 8.2. Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1142-1142; manuscript p. 218.

---

### Exercise 8.8

**Depends on:** Definition (8.2 constrained least squares), Definition (8.1 linear constraints)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.8** Prove Theorem 8.3.

**Note.** Asks for a proof of Theorem 8.3. Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1145-1145; manuscript p. 219.

---

### Exercise 8.9

**Depends on:** Definition (8.4 homoskedastic CLS variance estimator), Definition (8.1 linear constraints)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.9** Prove Theorem 8.4. That is, show $\mathbb{E}\left[s_{\text {cls }}^{2} \mid \boldsymbol{X}\right]=\sigma^{2}$ under the assumptions of the homoskedastic regression model and (8.1).

**Referenced equations:**

$$
\boldsymbol{R}^{\prime} \beta=\boldsymbol{c} \tag{8.1}
$$

**Note.** Asks for a proof of Theorem 8.4. Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1147-1147; manuscript p. 219.

---

### Exercise 8.10

**Depends on:** Definition (8.5 minimum distance estimator), Definition (8.2 constrained least squares)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.10** Verify (8.22), (8.23), and that the minimum distance estimator $\widetilde{\beta}_{\mathrm{md}}$ with $\widehat{\boldsymbol{W}}=\widehat{\boldsymbol{Q}}_{X X}$ equals the CLS estimator.

**Referenced equations:**

$$
\begin{aligned}
& \widetilde{\lambda}_{\mathrm{md}}=n\left(\boldsymbol{R}^{\prime} \widehat{\boldsymbol{W}}^{-1} \boldsymbol{R}\right)^{-1}\left(\boldsymbol{R}^{\prime} \widehat{\boldsymbol{\beta}}-\boldsymbol{c}\right)  \tag{8.22}
\end{aligned}
$$

$$
\begin{aligned}
& \widetilde{\beta}_{\mathrm{md}}=\widehat{\boldsymbol{\beta}}-\widehat{\boldsymbol{W}}^{-1} \boldsymbol{R}\left(\boldsymbol{R}^{\prime} \widehat{\boldsymbol{W}}^{-1} \boldsymbol{R}\right)^{-1}\left(\boldsymbol{R}^{\prime} \widehat{\beta}-\boldsymbol{c}\right) . \tag{8.23}
\end{aligned}
$$

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1149-1149; manuscript p. 219.

---

### Exercise 8.11

**Depends on:** Definition (8.5 minimum distance estimator), Assumption 8.1, Assumption 8.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.11** Prove Theorem 8.6.

**Note.** Asks for a proof of Theorem 8.6. Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1151-1151; manuscript p. 219.

---

### Exercise 8.12

**Depends on:** Definition (8.5 minimum distance estimator), Assumption 8.1, Assumption 8.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.12** Prove Theorem 8.7.

**Note.** Asks for a proof of Theorem 8.7. Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1153-1153; manuscript p. 219.

---

### Exercise 8.13

**Depends on:** Theorem 8.7, Definition (8.2 constrained least squares)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.13** Prove Theorem 8.8.

**Hint (unverified, from source exercise, not a proof):**
(Hint: Use that CLS is a special case of Theorem 8.7.)

**Note.** Asks for a proof of Theorem 8.8. Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1155-1155; manuscript p. 219.

---

### Exercise 8.14

**Depends on:** Theorem 8.7, Definition (8.8 efficient minimum distance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.14** Verify that (8.26) is $\boldsymbol{V}_{\beta}(\boldsymbol{W})$ with $\boldsymbol{W}=\boldsymbol{V}_{\beta}^{-1}$.

**Referenced equations:**

$$
\boldsymbol{V}_{\beta, \mathrm{emd}}=\boldsymbol{V}_{\beta}-\boldsymbol{V}_{\beta} \boldsymbol{R}\left(\boldsymbol{R}^{\prime} \boldsymbol{V}_{\beta} \boldsymbol{R}\right)^{-1} \boldsymbol{R}^{\prime} \boldsymbol{V}_{\beta} . \tag{8.26}
$$

**Note.** Asks for verification of (8.26) in Theorem 8.9. Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1158-1158; manuscript p. 219.

---

### Exercise 8.15

**Depends on:** Definition (8.8 efficient minimum distance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.15** Prove (8.27).

**Referenced equations:**

$$
\boldsymbol{V}_{\beta, \mathrm{emd}} \leq \boldsymbol{V}_{\beta} \tag{8.27}
$$

$$
\boldsymbol{V}_{\beta, \mathrm{emd}}=\boldsymbol{V}_{\beta}-\boldsymbol{V}_{\beta} \boldsymbol{R}\left(\boldsymbol{R}^{\prime} \boldsymbol{V}_{\beta} \boldsymbol{R}\right)^{-1} \boldsymbol{R}^{\prime} \boldsymbol{V}_{\beta} . \tag{8.26}
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: Use (8.26).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\boldsymbol{V}_{\beta} \in \mathbb{R}^{k \times k}$ is symmetric positive definite ($\boldsymbol{V}_{\beta} > 0$, equivalently $\boldsymbol{Q}_{XX} > 0$ and $\Omega > 0$) and $\boldsymbol{R} \in \mathbb{R}^{k \times q}$ has full column rank $\operatorname{rank}(\boldsymbol{R}) = q \le k$ so $(\boldsymbol{R}^{\prime}\boldsymbol{V}_{\beta}\boldsymbol{R})^{-1}$ in (8.26) exists.

**Note.** Asks for verification of (8.27) in Theorem 8.9. Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1160-1160; manuscript p. 219.

---

### Exercise 8.16

**Depends on:** Definition (8.1 exclusion restriction), Definition (8.2 constrained least squares), Definition (8.8 efficient minimum distance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.16** Verify (8.29), (8.30) and (8.31).

**Referenced equations:**

$$
\operatorname{avar}\left[\widetilde{\beta}_{1}\right]=\boldsymbol{Q}_{11}^{-1} \Omega_{11} \boldsymbol{Q}_{11}^{-1} . \tag{8.29}
$$

$$
\bar{\beta}_{1}=\widehat{\beta}_{1}-\widehat{\boldsymbol{V}}_{12} \widehat{\boldsymbol{V}}_{22}^{-1} \widehat{\beta}_{2} \tag{8.30}
$$

$$
\operatorname{avar}\left[\bar{\beta}_{1}\right]=\boldsymbol{V}_{11}-\boldsymbol{V}_{12} \boldsymbol{V}_{22}^{-1} \boldsymbol{V}_{21} . \tag{8.31}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume `Assumption 7.2`, validity of the exclusion restriction $\beta_{2} = 0$, $\Omega > 0$ (so $\boldsymbol{V}_{\beta} > 0$ and its lower-right $k_{2} \times k_{2}$ block satisfies $\boldsymbol{V}_{22} > 0$), and a consistent covariance estimator $\widehat{\boldsymbol{V}}_{\beta} \xrightarrow{p} \boldsymbol{V}_{\beta}$ (so $\widehat{\boldsymbol{V}}_{22}$ is invertible w.p.a. 1).

**Note.** Section 8.9 supplies the partition and the normalizations for the three estimators. Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1163-1163; manuscript p. 219.

---

### Exercise 8.17

**Depends on:** Definition (8.1 exclusion restriction), Definition (8.2 constrained least squares), Definition (8.8 efficient minimum distance estimator), Result (8.9 exclusion restriction variances)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.17** Verify (8.32), (8.33), and (8.34).

**Referenced equations:**

$$
\begin{aligned}
& \operatorname{avar}\left[\widehat{\beta}_{1}\right]=\frac{2}{3}  \tag{8.32}
\end{aligned}
$$

$$
\begin{aligned}
& \operatorname{avar}\left[\widetilde{\beta}_{1}\right]=1  \tag{8.33}
\end{aligned}
$$

$$
\begin{aligned}
& \operatorname{avar}\left[\bar{\beta}_{1}\right]=\frac{5}{8} . \tag{8.34}
\end{aligned}
$$

**Note.** Section 8.9 specifies the block matrices, moments and perturbations used in the three variance formulas. Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1165-1165; manuscript p. 219.

---

### Exercise 8.18

**Depends on:** Definition (8.8 efficient minimum distance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.18** Suppose you have two independent samples each with $n$ observations which satisfy the models $Y_{1}=X_{1}^{\prime} \beta_{1}+e_{1}$ with $\mathbb{E}\left[X_{1} e_{1}\right]=0$ and $Y_{2}=X_{2}^{\prime} \beta_{2}+e_{2}$ with $\mathbb{E}\left[X_{2} e_{2}\right]=0$ where $\beta_{1}$ and $\beta_{2}$ are both $k \times 1$. You estimate $\beta_{1}$ and $\beta_{2}$ by OLS on each sample, with consistent asymptotic covariance matrix estimators $\widehat{\boldsymbol{V}}_{\beta_{1}}$ and $\widehat{\boldsymbol{V}}_{\beta_{2}}$. Consider efficient minimum distance estimation under the restriction $\beta_{1}=\beta_{2}$.

(a) Find the estimator $\widetilde{\beta}$ of $\beta=\beta_{1}=\beta_{2}$.

(b) Find the asymptotic distribution of $\widetilde{\beta}$.

(c) How would you approach the problem if the sample sizes are different, say $n_{1}$ and $n_{2}$?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume that within each independent sample $s \in \{1, 2\}$, observations are i.i.d. satisfying `Assumption 7.2` ($\mathbb{E}[Y_{s}^{4}] < \infty$, $\mathbb{E}\|X_{s}\|^{4} < \infty$, $\boldsymbol{Q}_{s} = \mathbb{E}[X_{s}X_{s}^{\prime}] > 0$) with positive definite score covariances $\Omega_{s} = \mathbb{E}[X_{s}X_{s}^{\prime}e_{s}^{2}] > 0$ (so $\boldsymbol{V}_{\beta_{s}} > 0$ and $\widehat{\boldsymbol{V}}_{\beta_{s}} > 0$ w.p.a. 1), and that the restriction $\beta_{1} = \beta_{2} = \beta$ holds in part (b); in part (c), nondegenerate two-sample asymptotics require $n_{1}, n_{2} \to \infty$ with a non-vanishing sample-size ratio $n_{1}/(n_{1} + n_{2}) \to \tau \in (0, 1)$.

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1167-1173; manuscript p. 219.

---

### Exercise 8.19

**Depends on:** Definition (8.2 constrained least squares), Definition (8.8 efficient minimum distance estimator), Definition (8.15 inequality-constrained estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.19** Use the `cps09mar` dataset and the subsample of white male Hispanics.

(a) Estimate the regression
$$
\begin{aligned}
\widehat{\log (\mathit{wage})} & =\beta_{1} \mathit{education}+\beta_{2} \mathit{experience}+\beta_{3} \mathit{experience}{ }^{2} / 100+\beta_{4} \mathit{married}_{1} \\
& +\beta_{5} \mathit{married}_{2}+\beta_{6} \mathit{married}_{3}+\beta_{7} \mathit{widowed}+\beta_{8} \mathit{divorced}+\beta_{9} \mathit{separated}+\beta_{10}
\end{aligned}
$$
where $\mathit{married}_{1}$, $\mathit{married}_{2}$, and $\mathit{married}_{3}$ are the first three marital codes listed in Section 3.22.

(b) Estimate the equation by CLS imposing the constraints $\beta_{4}=\beta_{7}$ and $\beta_{8}=\beta_{9}$. Report the estimates and standard errors.

(c) Estimate the equation using efficient minimum distance imposing the same constraints. Report the estimates and standard errors.

(d) Under what constraint on the coefficients is the wage equation non-decreasing in experience for experience up to 50?

(e) Estimate the equation imposing $\beta_{4}=\beta_{7}, \beta_{8}=\beta_{9}$, and the inequality from part (d).

**Note.** The first three marital codes are specified in Section 3.22. Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1175-1192; manuscript p. 219.

---

### Exercise 8.20

**Depends on:** Definition (8.15 inequality-constrained estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.20** Take the model

$$
\begin{aligned}
Y & =m(X)+e \\
m(x) & =\beta_{0}+\beta_{1} x+\beta_{2} x^{2}+\cdots+\beta_{p} x^{p} \\
\mathbb{E}\left[X^{j} e\right] & =0, \quad j=0, \ldots, p \\
g(x) & =\frac{d}{d x} m(x)
\end{aligned}
$$

with i.i.d. observations $\left(Y_{i}, X_{i}\right), i=1, \ldots, n$. The order of the polynomial $p$ is known.

(a) How should we interpret the function $m(x)$ given the projection assumption? How should we interpret $g(x)$? (Briefly)

(b) Describe an estimator $\widehat{g}(x)$ of $g(x)$.

(c) Find the asymptotic distribution of $\sqrt{n}(\widehat{g}(x)-g(x))$ as $n \rightarrow \infty$.

(d) Show how to construct an asymptotic 95\% confidence interval for $g(x)$ (for a single $x$).

(e) Assume $p=2$. Describe how to estimate $g(x)$ imposing the constraint that $m(x)$ is concave.

(f) Assume $p=2$. Describe how to estimate $g(x)$ imposing the constraint that $m(u)$ is increasing on the region $u \in\left[x_{L}, x_{U}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume polynomial degree $p \ge 1$ (at $p = 0$, $g(x) \equiv 0$ is degenerate), $\mathbb{E}[Y^{4}] < \infty$, finite $4p$-th regressor moment $\mathbb{E}[X^{4p}] < \infty$ (so the stacked basis $Z := (1, X, \dots, X^{p})^{\prime} \in \mathbb{R}^{p+1}$ satisfies $\mathbb{E}\|Z\|^{4} < \infty$), support of $X$ containing at least $p + 1$ distinct points in $\mathbb{R}$ (so $\mathbb{E}[ZZ^{\prime}] > 0$ and $(\beta_{0}, \dots, \beta_{p})^{\prime}$ is uniquely identified), and $\mathbb{E}[ZZ^{\prime}e^{2}] > 0$ so the asymptotic variance of $\widehat{g}(x)$ in parts (c)–(d) is strictly positive at every $x \in \mathbb{R}$; in part (f), assume $-\infty < x_{L} \le x_{U} < \infty$.

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1194-1217; manuscript p. 220.

---

### Exercise 8.21

**Depends on:** Definition (8.2 constrained least squares), Definition (8.8 efficient minimum distance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.21** Take the linear model with restrictions $Y=X^{\prime} \beta+e$ with $\mathbb{E}[X e]=0$ and $\boldsymbol{R}^{\prime} \beta=\boldsymbol{c}$. Consider three estimators for $\beta$:

- $\widehat{\beta}$ the unconstrained least squares estimator
- $\widetilde{\beta}$ the constrained least squares estimator
- $\bar{\beta}$ the constrained efficient minimum distance estimator

For the three estimator define the residuals $\widehat{e}_{i}=Y_{i}-X_{i}^{\prime} \widehat{\beta}, \widetilde{e}_{i}=Y_{i}-X_{i}^{\prime} \widetilde{\beta}, \bar{e}_{i}=Y_{i}-X_{i}^{\prime} \bar{\beta}$, and variance estimators $\widehat{\sigma}^{2}=n^{-1} \sum_{i=1}^{n} \widehat{e}_{i}^{2}, \widetilde{\sigma}^{2}=n^{-1} \sum_{i=1}^{n} \widetilde{e}_{i}^{2}$, and $\bar{\sigma}^{2}=n^{-1} \sum_{i=1}^{n} \bar{e}_{i}^{2}$.

(a) As $\bar{\beta}$ is the most efficient estimator and $\widehat{\beta}$ the least, do you expect $\bar{\sigma}^{2}<\widetilde{\sigma}^{2}<\widehat{\sigma}^{2}$ in large samples?

(b) Consider the statistic
$$
T_{n}=\widehat{\sigma}^{-2} \sum_{i=1}^{n}\left(\widehat{e}_{i}-\widetilde{e}_{i}\right)^{2} .
$$
Find the asymptotic distribution for $T_{n}$ when $\boldsymbol{R}^{\prime} \beta=\boldsymbol{c}$ is true.

(c) Does the result of the previous question simplify when the error $e_{i}$ is homoskedastic?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y_{i}, X_{i})_{i=1}^{n}$ satisfying `Assumption 7.2` ($\mathbb{E}[Y^{4}] < \infty$, $\mathbb{E}\|X\|^{4} < \infty$, $\boldsymbol{Q}_{XX} = \mathbb{E}[XX^{\prime}] > 0$), full constraint rank $\operatorname{rank}(\boldsymbol{R}) = q$ ($1 \le q \le k$), strict error-variance positivity $\sigma^{2} = \mathbb{E}[e^{2}] > 0$ (so $\widehat{\sigma}^{-2}$ is well-defined w.p.a. 1 in part (b)), and $\Omega = \mathbb{E}[XX^{\prime}e^{2}] > 0$ with $\widehat{\boldsymbol{V}}_{\beta} \xrightarrow{p} \boldsymbol{V}_{\beta}$ so $\bar{\beta}$ is well-defined w.p.a. 1; in part (c), interpret homoskedasticity as $\mathbb{E}[e^{2} \mid X] = \sigma^{2}$ (or $\operatorname{cov}(XX^{\prime}, e^{2}) = 0$).

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1219-1235; manuscript p. 220.

---

### Exercise 8.22

**Depends on:** Definition (8.2 constrained least squares)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.22** Take the linear model $Y=X_{1} \beta_{1}+X_{2} \beta_{2}+e$ with $\mathbb{E}[X e]=0$. Consider the restriction $\frac{\beta_{1}}{\beta_{2}}=2$.

(a) Find an explicit expression for the CLS estimator $\widetilde{\beta}=\left(\widetilde{\beta}_{1}, \widetilde{\beta}_{2}\right)$ of $\beta=\left(\beta_{1}, \beta_{2}\right)$ under the restriction. Your answer should be specific to the restriction. It should not be a generic formula for an abstract general restriction.

(b) Derive the asymptotic distribution of $\widetilde{\beta}_{1}$ under the assumption that the restriction is true.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume scalar regressors $X = (X_{1}, X_{2})^{\prime} \in \mathbb{R}^{2}$, i.i.d. observations $(Y_{i}, X_{1i}, X_{2i})_{i=1}^{n}$ satisfying `Assumption 7.2` ($\mathbb{E}[Y^{4}] < \infty$, $\mathbb{E}\|X\|^{4} < \infty$, $\boldsymbol{Q}_{XX} = \mathbb{E}[XX^{\prime}] > 0$, with full sample rank $\operatorname{rank}(\boldsymbol{X}) = 2$), and either interpret the restriction on its closed linear extension $\beta_{1} - 2\beta_{2} = 0$ or assume the true parameter satisfies $\beta_{2} \ne 0$ (since the literal ratio $\beta_{1}/\beta_{2} = 2$ excludes the origin $(0, 0)^{\prime}$, leaving the feasible set non-closed if the constrained line minimizer hits $\widetilde{\beta}_{2} = 0$).

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1237-1241; manuscript p. 220.
