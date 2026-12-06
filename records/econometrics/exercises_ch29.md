<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch29.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 10 entries (10 Exercise); 10 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 29.1

**Depends on:** Definition (29.5 group-penalized ridge regression), Definition (29.5 cross-validation ridge estimator), Theorem 3.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 29.1** Prove Theorem 29.1. Hint: The proof is similar to that of Theorem 3.7.

**Note (addendum).** Mathematical completion (problem hypotheses): Correct the printed slip $\sum _ {j \ne i} X _ {j}Y _ {i}$ to $\sum _ {j \ne i} X _ {j}Y _ {j}$ in `Definition (29.5 cross-validation ridge estimator)`, and assume $n \ge 2$, $𝑿^{\prime}𝑿 + \Lambda$ is invertible, and $\sum _ {j \ne i} X _ {j}X _ {j}^{\prime} + \Lambda$ is invertible with $X _ {i}^{\prime}(𝑿^{\prime}𝑿 + \Lambda)^{-1}X _ {i} \ne 1$ (all of which hold automatically without rank restrictions on $𝑿$ whenever ${\Lambda \gt 0}$ is strictly positive definite, and require deleted-sample full rank on unpenalized blocks when some diagonal entries of $\Lambda$ equal zero).

**Note.** Asks for a proof of Theorem 29.1. Section 29.24 Exercises. Source passage: Ch_29/Ch_29.md, lines 1253-1253; manuscript p. 956.

---

### Exercise 29.2

**Depends on:** Definition (29.5 group-penalized ridge regression), Definition (29.5 Mallows ridge criterion)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 29.2** Show that (29.7) is the Mallows criterion for ridge regression. For a definition of the Mallows criterion see Section 28.6.

**Referenced equations:**

$$
    C(\lambda)=\sum _ {i=1}^{n} \widehat{e} _ {i}(\lambda)^{2}+2 \widehat{\sigma}^{2} \mathop{\mathrm{tr}}\nolimits\left(\left(𝑿^{\prime} 𝑿+\Lambda\right)^{-1}\left(𝑿^{\prime} 𝑿\right)\right) . \qquad (29.7)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝑿^{\prime}𝑿 + \Lambda$ is invertible, $\Lambda$ is nonrandom (or $\sigma(𝑿)$-measurable) so the ridge fitted-value map is linear in $𝒀$ as required by `Definition (28.6 Mallows criterion)`, $𝔼[𝒆 \mid 𝑿] = 𝟎$ and $\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ ($0 \lt \sigma^{2} \lt \infty$), and $n \gt \mathop{\mathrm{rank}}\nolimits(𝑿) = p$ when $\widehat{\sigma}^{2}$ denotes the full-model least squares error variance estimator.

**Note.** Section 29.24 Exercises. Source passage: Ch_29/Ch_29.md, lines 1255-1255; manuscript p. 956.

---

### Exercise 29.3

**Depends on:** Definition (29.5 ridge regression estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 29.3** Derive the conditional bias (29.8) and variance (29.9) of the ridge regression estimator.

**Referenced equations:**

$$
    \mathop{\mathrm{bias}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]=-\lambda\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \beta . \qquad (29.8)
$$

$$
    \mathop{\mathrm{var}}\nolimits\left[\widehat{\beta} _ {\text {ridge }} \mid 𝑿\right]=\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿+\lambda 𝑰 _ {p}\right)^{-1} \qquad (29.9)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are mutually independent across $i = 1, \dots, n$ with $Y _ {i} = X _ {i}^{\prime}\beta + e _ {i}$, $𝔼[e _ {i} \mid X _ {i}] = 0$ a.s., $\sigma^{2}(X _ {i}) = 𝔼[e _ {i}^{2} \mid X _ {i}] \lt \infty$ a.s. for each $i = 1, \dots, n$, and ${\lambda \gt 0}$ is nonrandom (or $\sigma(𝑿)$-measurable).

**Note.** Asks for a proof of Result (29.6 conditional bias and variance of ridge). Section 29.24 Exercises. Source passage: Ch_29/Ch_29.md, lines 1257-1257; manuscript p. 956.

---

### Exercise 29.4

**Depends on:** Definition (29.5 ridge regression estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 29.4** Show that the ridge regression estimator can be computed as least squares applied to an augmented data set. Take the original data $(𝒀, 𝑿)$. Add $p$ 0's to $𝒀$ and $p$ rows of $\sqrt{\lambda} 𝑰 _ {p}$ to $𝑿$, apply least squares, and show that this equals $\widehat{\beta} _ {\text {ridge }}$.

**Note.** Section 29.24 Exercises. Source passage: Ch_29/Ch_29.md, lines 1259-1259; manuscript p. 956.

---

### Exercise 29.5

**Depends on:** Definition (29.5 ridge regression estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 29.5** Which estimator produces a higher regression $R^{2}$, least squares or ridge regression?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume ${\lambda \gt 0}$, non-constant outcomes $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} \gt 0$, and define regression $R^{2}$ via the residual sum of squares formula $R^{2} = 1 - \sum _ {i=1}^{n}\widehat{e} _ {i}^{2}/\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2}$ (since for penalized ridge regression, fitted values and residuals are generally not orthogonal and residuals need not sum to zero, so the explained-sum-of-squares ratio $\sum _ {i=1}^{n}(\widehat{Y} _ {i} - \bar{Y})^{2}/\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2}$ is not equivalent); also distinguish weak dominance ($\ge$) from strict dominance ($\gt$, which additionally requires $𝑿^{\prime}𝒀 \ne 𝟎$, or non-zero centered cross-product when an unpenalized intercept is included).

**Note.** Section 29.24 Exercises. Source passage: Ch_29/Ch_29.md, lines 1261-1261; manuscript p. 956.

---

### Exercise 29.6

**Depends on:** Definition (29.5 ridge regression estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 29.6** Does ridge regression require that the columns of $𝑿$ linearly independent? Take a sample $(𝒀, 𝑿)$. Create the augmented regressor set $\widetilde{𝑿}=(𝑿, 𝑿)$ (add a duplicate of each regressor) and let $\left(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}\right)$ be the ridge regression coefficients for the regression of $𝒀$ on $\widetilde{𝑿}$. Show that $\widehat{\beta} _ {1}=\widehat{\beta} _ {2}=\frac{1}{2}\left(𝑿^{\prime} 𝑿+𝑰 _ {p} \widetilde{\lambda}\right)^{-1}\left(𝑿^{\prime} 𝒀\right)$ with $\widetilde{\lambda}=\lambda / 2$.

**Note.** Section 29.24 Exercises. Source passage: Ch_29/Ch_29.md, lines 1263-1263; manuscript p. 956.

---

### Exercise 29.7

**Depends on:** Definition (29.8 Lasso estimator), Exercise 29.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 29.7** Repeat the previous question for Lasso regression. Show that the Lasso coefficient estimates $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$ are individually indeterminate but their sum satisfies $\widehat{\beta} _ {1}+\widehat{\beta} _ {2}=\widehat{\beta} _ {\text {Lasso }}$, the coefficients from the Lasso regression of $𝒀$ on $𝑿$.

**Note (addendum).** Mathematical completion (problem hypotheses): For $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$ to be individually indeterminate, assume ${\lambda \gt 0}$ and $\Vert2𝑿^{\prime}𝒀\Vert _ {\infty} \gt \lambda$ so that $\widehat{\beta} _ {\mathrm{Lasso}} \ne 𝟎$ (if $\Vert2𝑿^{\prime}𝒀\Vert _ {\infty} \le \lambda$, then $\widehat{\beta} _ {\mathrm{Lasso}} = 𝟎$ and $\widehat{\beta} _ {1} = \widehat{\beta} _ {2} = 𝟎$ is uniquely determined); also assume $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in ℝ^{p}}\mathop{\mathrm{SSE}}\nolimits _ {1}(\beta, \lambda)$ on $(𝒀, 𝑿)$ is a singleton, or else interpret $\widehat{\beta} _ {1} + \widehat{\beta} _ {2} = \widehat{\beta} _ {\mathrm{Lasso}}$ as equality between the set of sums $\lbrace\widehat{\beta} _ {1} + \widehat{\beta} _ {2}\rbrace$ of augmented Lasso minimizers and the set of Lasso minimizers on $(𝒀, 𝑿)$.

**Note.** Section 29.24 Exercises. Source passage: Ch_29/Ch_29.md, lines 1265-1265; manuscript p. 956.

---

### Exercise 29.8

**Depends on:** Definition (29.15 regression tree and terminology), Procedure (29.15 regression sample split algorithm)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 29.8** You have the continuous variables $(Y, X)$ with $X \geq 0$ and you want to estimate a regression tree for $𝔼[Y \mid X]$. A friend suggests adding a quadratic $X^{2}$ to the variables for added flexibility. Does this make sense?

**Note.** Section 29.24 Exercises. Source passage: Ch_29/Ch_29.md, lines 1267-1267; manuscript p. 956.

---

### Exercise 29.9

**Depends on:** Definition (29.8 Lasso estimator), Definition (29.9 K-fold CV and 1se rule for Lasso)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 29.9** Take the cpsmar09 dataset and the subsample of Asian women $(n=1149)$. Estimate a Lasso linear regression of log(wage) on the following variables: *education*; dummies for *education* equalling 12, 13, 14, 15, 16, 18, and 20; *experience/40* in powers from 1 to 9; dummies for marriage categories married, divorced, separated, widowed, never married; dummies for the four regions; dummy for union membership. Report the estimated model and coefficients.

**Note (addendum).** Mathematical completion (problem hypotheses): Because the listed regressors include exhaustive dummy sets for all five marital categories and all four geographic regions, including an unpenalized intercept introduces exact collinearity among the unpenalized/dummy columns (which penalized Lasso handles, unlike OLS, but requires fixing whether an unpenalized intercept is included or reference categories are omitted); replicability also requires specifying regressor standardization (mean zero, unit variance), the number of CV folds $K$, the penalty selection rule (`lambda.min` vs `1se`), and the random-number seed for the $K$-fold partition.

**Note.** Section 29.24 Exercises. Source passage: Ch_29/Ch_29.md, lines 1269-1269; manuscript p. 956.

---

### Exercise 29.10

**Depends on:** Exercise 29.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 29.10** Repeat the above exercise using the subsample of Hispanic men ( $n=4547$ ).

**Note (addendum).** Mathematical completion (problem hypotheses): As in `Exercise 29.9`, replicability requires fixing the intercept/reference-dummy convention for the exhaustive marriage and region indicator sets, regressor standardization, number of folds $K$, CV selection rule (`lambda.min` vs `1se`), and random partition seed.

**Note.** Section 29.24 Exercises. Source passage: Ch_29/Ch_29.md, lines 1271-1271; manuscript p. 956.
