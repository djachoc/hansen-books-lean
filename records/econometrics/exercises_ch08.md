<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch08.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 22 entries (22 Exercise); 22 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 8.1

**Depends on:** Definition (8.2 constrained least squares)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.1** In the model $Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e$, show directly from definition (8.3) that the CLS estimator of $\beta=\left(\beta _ {1}, \beta _ {2}\right)$ subject to the constraint that $\beta _ {2}=0$ is the OLS regression of $Y$ on $X _ {1}$.

**Referenced equations:**

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\underset{𝑹^{\prime} \beta=𝒄}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits(\beta) \qquad (8.3)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): For the constrained minimizer in (8.3) and the OLS regression of $Y$ on $X _ {1}$ to be uniquely defined, assume $n \ge k _ {1}$ and that the retained sample regressor matrix $𝑿 _ {1} = (X _ {11}, \dots, X _ {1n})^{\prime} \in ℝ^{n \times k _ {1}}$ has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {1}) = k _ {1}$ ($\sum _ {i=1}^{n}X _ {1i}X _ {1i}^{\prime} \gt 0$), reading $\beta = (\beta _ {1}^{\prime}, \beta _ {2}^{\prime})^{\prime}$ as stacked column subvectors.

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1126-1126; manuscript p. 218.

---

### Exercise 8.2

**Depends on:** Definition (8.2 constrained least squares)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.2** In the model $Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e$, show directly from definition (8.3) that the CLS estimator of $\beta=\left(\beta _ {1}, \beta _ {2}\right)$ subject to the constraint $\beta _ {1}=𝒄$ (where $𝒄$ is some given vector) is OLS of $Y-X _ {1}^{\prime} 𝒄$ on $X _ {2}$.

**Referenced equations:**

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\underset{𝑹^{\prime} \beta=𝒄}{\mathop{\mathrm{argmin}}\nolimits} \mathop{\mathrm{SSE}}\nolimits(\beta) \qquad (8.3)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\beta = (\beta _ {1}^{\prime}, \beta _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1}+k _ {2}}$, $𝒄 \in ℝ^{k _ {1}}$, $n \ge k _ {2}$, and that the unrestricted regressor block $𝑿 _ {2} = (X _ {21}, \dots, X _ {2n})^{\prime} \in ℝ^{n \times k _ {2}}$ has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {2}) = k _ {2}$ ($\sum _ {i=1}^{n}X _ {2i}X _ {2i}^{\prime} \gt 0$) so both the CLS minimizer and the stated OLS estimator are uniquely defined.

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1128-1128; manuscript p. 218.

---

### Exercise 8.3

**Depends on:** Definition (8.2 constrained least squares)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.3** In the model $Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e$, with $\beta _ {1}$ and $\beta _ {2}$ each $k \times 1$, find the CLS estimator of $\beta=\left(\beta _ {1}, \beta _ {2}\right)$ subject to the constraint that $\beta _ {1}=-\beta _ {2}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Reading $\beta = (\beta _ {1}^{\prime}, \beta _ {2}^{\prime})^{\prime} \in ℝ^{2k}$, uniqueness of the CLS estimator requires $\ker(𝑿) \cap \lbrace(\beta _ {1}^{\prime}, \beta _ {2}^{\prime})^{\prime} \in ℝ^{2k} : \beta _ {1} + \beta _ {2} = 0\rbrace = \lbrace0\rbrace$ (with $n \ge k$), for which full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿) = 2k$ ($n \ge 2k$) of the stacked design $𝑿 = [𝑿 _ {1}, 𝑿 _ {2}]$ is sufficient (and required if invoking the general formula (8.8)).

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1130-1130; manuscript p. 218.

---

### Exercise 8.4

**Depends on:** Definition (8.2 constrained least squares), Definition (8.8 efficient minimum distance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.4** In the linear projection model $Y=\alpha+X^{\prime} \beta+e$ consider the restriction $\beta=0$.

(a) Find the CLS estimator of $\alpha$ under the restriction $\beta=0$.

(b) Find an expression for the efficient minimum distance estimator of $\alpha$ under the restriction $\beta=0$.

**Note (addendum).** Mathematical completion (problem hypotheses): In the unrestricted linear projection with intercept, both $𝔼[e] = 0$ and $𝔼[X e] = 0$ hold ($X \in ℝ^{k}$). Part (a) requires $n \ge 1$, while part (b) additionally requires $n \gt k + 1$, full column rank $k + 1$ of the sample design matrix with rows $(1, X _ {i}^{\prime})$, and nonsingularity of the estimated $k \times k$ slope covariance block $\widehat{𝑽} _ {\beta\beta} \gt 0$ in a covariance estimator $\widehat{𝑽}$ for $(\widehat{\alpha}, \widehat{\beta}^{\prime})^{\prime}$ (insured w.p.a. 1 under i.i.d. sampling with finite fourth moments and $𝔼[(X - 𝔼[X])(X - 𝔼[X])^{\prime}e^{2}] \gt 0$).

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1132-1136; manuscript p. 218.

---

### Exercise 8.5

**Depends on:** Result (8.2 closed-form CLS estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.5** Verify that for $\widetilde{\beta} _ {\text {cls }}$ defined in (8.8) that $𝑹^{\prime} \widetilde{\beta} _ {\mathrm{cls}}=𝒄$.

**Referenced equations:**

$$
    \widetilde{\beta} _ {\mathrm{cls}}=\widehat{\beta} _ {\mathrm{ols}}-\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\left[𝑹^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑹\right]^{-1}\left(𝑹^{\prime} \widehat{\beta} _ {\mathrm{ols}}-𝒄\right) . \qquad (8.8)
$$

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1138-1138; manuscript p. 218.

---

### Exercise 8.6

**Depends on:** Definition (8.2 constrained least squares), Definition (8.2 CLS residuals)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.6** Prove Theorem 8.1.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ ($𝑿^{\prime}𝑿 \gt 0$), $𝑹 \in ℝ^{k \times q}$ with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$, and—for parts 1–3 of `Theorem 8.1`—the linear error representation $𝒀 = 𝑿\beta + 𝒆$ at a vector $\beta \in ℝ^{k}$ satisfying the constraint $𝑹^{\prime}\beta = 𝒄$ in (8.1).

**Note.** Asks for a proof of Theorem 8.1. Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1140-1140; manuscript p. 218.

---

### Exercise 8.7

**Depends on:** Theorem 8.1, Definition (8.1 linear constraints)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.7** Prove Theorem 8.2, that is, $𝔼\left[\widetilde{\beta} _ {\mathrm{cls}} \mid 𝑿\right]=\beta$, under the assumptions of the linear regression regression model and (8.1).

**Referenced equations:**

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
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
**Exercise 8.9** Prove Theorem 8.4. That is, show $𝔼\left[s _ {\text {cls }}^{2} \mid 𝑿\right]=\sigma^{2}$ under the assumptions of the homoskedastic regression model and (8.1).

**Referenced equations:**

$$
    𝑹^{\prime} \beta=𝒄 \qquad (8.1)
$$

**Note.** Asks for a proof of Theorem 8.4. Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1147-1147; manuscript p. 219.

---

### Exercise 8.10

**Depends on:** Definition (8.5 minimum distance estimator), Definition (8.2 constrained least squares)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.10** Verify (8.22), (8.23), and that the minimum distance estimator $\widetilde{\beta} _ {\mathrm{md}}$ with $\widehat{𝑾}=\widehat{𝑸} _ {X X}$ equals the CLS estimator.

**Referenced equations:**

$$
    \begin{aligned}
    & \widetilde{\lambda} _ {\mathrm{md}}=n\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\boldsymbol{\beta}}-𝒄\right)  \qquad (8.22)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \widetilde{\beta} _ {\mathrm{md}}=\widehat{\boldsymbol{\beta}}-\widehat{𝑾}^{-1} 𝑹\left(𝑹^{\prime} \widehat{𝑾}^{-1} 𝑹\right)^{-1}\left(𝑹^{\prime} \widehat{\beta}-𝒄\right) . \qquad (8.23)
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
**Exercise 8.14** Verify that (8.26) is $𝑽 _ {\beta}(𝑾)$ with $𝑾=𝑽 _ {\beta}^{-1}$.

**Referenced equations:**

$$
    𝑽 _ {\beta, \mathrm{emd}}=𝑽 _ {\beta}-𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} . \qquad (8.26)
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
    𝑽 _ {\beta, \mathrm{emd}} \leq 𝑽 _ {\beta} \qquad (8.27)
$$

$$
    𝑽 _ {\beta, \mathrm{emd}}=𝑽 _ {\beta}-𝑽 _ {\beta} 𝑹\left(𝑹^{\prime} 𝑽 _ {\beta} 𝑹\right)^{-1} 𝑹^{\prime} 𝑽 _ {\beta} . \qquad (8.26)
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: Use (8.26).

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝑽 _ {\beta} \in ℝ^{k \times k}$ is symmetric positive definite ($𝑽 _ {\beta} \gt 0$, equivalently $𝑸 _ {XX} \gt 0$ and ${\Omega \gt 0}$) and $𝑹 \in ℝ^{k \times q}$ has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$ so $(𝑹^{\prime}𝑽 _ {\beta}𝑹)^{-1}$ in (8.26) exists.

**Note.** Asks for verification of (8.27) in Theorem 8.9. Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1160-1160; manuscript p. 219.

---

### Exercise 8.16

**Depends on:** Definition (8.1 exclusion restriction), Definition (8.2 constrained least squares), Definition (8.8 efficient minimum distance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.16** Verify (8.29), (8.30) and (8.31).

**Referenced equations:**

$$
    \mathop{\mathrm{avar}}\nolimits\left[\widetilde{\beta} _ {1}\right]=𝑸 _ {11}^{-1} \Omega _ {11} 𝑸 _ {11}^{-1} . \qquad (8.29)
$$

$$
    \bar{\beta} _ {1}=\widehat{\beta} _ {1}-\widehat{𝑽} _ {12} \widehat{𝑽} _ {22}^{-1} \widehat{\beta} _ {2} \qquad (8.30)
$$

$$
    \mathop{\mathrm{avar}}\nolimits\left[\bar{\beta} _ {1}\right]=𝑽 _ {11}-𝑽 _ {12} 𝑽 _ {22}^{-1} 𝑽 _ {21} . \qquad (8.31)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume `Assumption 7.2`, validity of the exclusion restriction $\beta _ {2} = 0$, ${\Omega \gt 0}$ (so $𝑽 _ {\beta} \gt 0$ and its lower-right $k _ {2} \times k _ {2}$ block satisfies $𝑽 _ {22} \gt 0$), and a consistent covariance estimator $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ (so $\widehat{𝑽} _ {22}$ is invertible w.p.a. 1).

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
    & \mathop{\mathrm{avar}}\nolimits\left[\widehat{\beta} _ {1}\right]=\frac{2}{3}  \qquad (8.32)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \mathop{\mathrm{avar}}\nolimits\left[\widetilde{\beta} _ {1}\right]=1  \qquad (8.33)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \mathop{\mathrm{avar}}\nolimits\left[\bar{\beta} _ {1}\right]=\frac{5}{8} . \qquad (8.34)
    \end{aligned}
$$

**Note.** Section 8.9 specifies the block matrices, moments and perturbations used in the three variance formulas. Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1165-1165; manuscript p. 219.

---

### Exercise 8.18

**Depends on:** Definition (8.8 efficient minimum distance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.18** Suppose you have two independent samples each with $n$ observations which satisfy the models $Y _ {1}=X _ {1}^{\prime} \beta _ {1}+e _ {1}$ with $𝔼\left[X _ {1} e _ {1}\right]=0$ and $Y _ {2}=X _ {2}^{\prime} \beta _ {2}+e _ {2}$ with $𝔼\left[X _ {2} e _ {2}\right]=0$ where $\beta _ {1}$ and $\beta _ {2}$ are both $k \times 1$. You estimate $\beta _ {1}$ and $\beta _ {2}$ by OLS on each sample, with consistent asymptotic covariance matrix estimators $\widehat{𝑽} _ {\beta _ {1}}$ and $\widehat{𝑽} _ {\beta _ {2}}$. Consider efficient minimum distance estimation under the restriction $\beta _ {1}=\beta _ {2}$.

(a) Find the estimator $\widetilde{\beta}$ of $\beta=\beta _ {1}=\beta _ {2}$.

(b) Find the asymptotic distribution of $\widetilde{\beta}$.

(c) How would you approach the problem if the sample sizes are different, say $n _ {1}$ and $n _ {2}$?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume that within each independent sample $s \in \lbrace1, 2\rbrace$, observations are i.i.d. satisfying `Assumption 7.2` ($𝔼[Y _ {s}^{4}] \lt \infty$, $𝔼\Vert X _ {s}\Vert^{4} \lt \infty$, $𝑸 _ {s} = 𝔼[X _ {s}X _ {s}^{\prime}] \gt 0$) with positive definite score covariances $\Omega _ {s} = 𝔼[X _ {s}X _ {s}^{\prime}e _ {s}^{2}] \gt 0$ (so $𝑽 _ {\beta _ {s}} \gt 0$ and $\widehat{𝑽} _ {\beta _ {s}} \gt 0$ w.p.a. 1), and that the restriction $\beta _ {1} = \beta _ {2} = \beta$ holds in part (b); in part (c), nondegenerate two-sample asymptotics require $n _ {1}, n _ {2} \to \infty$ with a non-vanishing sample-size ratio $n _ {1}/(n _ {1} + n _ {2}) \to \tau \in (0, 1)$.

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
    \widehat{\log (\mathit{wage})} & =\beta _ {1} \mathit{education}+\beta _ {2} \mathit{experience}+\beta _ {3} \mathit{experience}{ }^{2} / 100+\beta _ {4} \mathit{married} _ {1} \cr
    & +\beta _ {5} \mathit{married} _ {2}+\beta _ {6} \mathit{married} _ {3}+\beta _ {7} \mathit{widowed}+\beta _ {8} \mathit{divorced}+\beta _ {9} \mathit{separated}+\beta _ {10}
    \end{aligned}
$$

where $\mathit{married} _ {1}$, $\mathit{married} _ {2}$, and $\mathit{married} _ {3}$ are the first three marital codes listed in Section 3.22.

(b) Estimate the equation by CLS imposing the constraints $\beta _ {4}=\beta _ {7}$ and $\beta _ {8}=\beta _ {9}$. Report the estimates and standard errors.

(c) Estimate the equation using efficient minimum distance imposing the same constraints. Report the estimates and standard errors.

(d) Under what constraint on the coefficients is the wage equation non-decreasing in experience for experience up to 50?

(e) Estimate the equation imposing $\beta _ {4}=\beta _ {7}, \beta _ {8}=\beta _ {9}$, and the inequality from part (d).

**Note.** The first three marital codes are specified in Section 3.22. Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1175-1192; manuscript p. 219.

---

### Exercise 8.20

**Depends on:** Definition (8.15 inequality-constrained estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.20** Take the model

$$
    \begin{aligned}
    Y & =m(X)+e \cr
    m(x) & =\beta _ {0}+\beta _ {1} x+\beta _ {2} x^{2}+\cdots+\beta _ {p} x^{p} \cr
    𝔼\left[X^{j} e\right] & =0, \quad j=0, \ldots, p \cr
    g(x) & =\frac{d}{d x} m(x)
    \end{aligned}
$$

with i.i.d. observations $\left(Y _ {i}, X _ {i}\right), i=1, \ldots, n$. The order of the polynomial $p$ is known.

(a) How should we interpret the function $m(x)$ given the projection assumption? How should we interpret $g(x)$? (Briefly)

(b) Describe an estimator $\widehat{g}(x)$ of $g(x)$.

(c) Find the asymptotic distribution of $\sqrt{n}(\widehat{g}(x)-g(x))$ as $n \rightarrow \infty$.

(d) Show how to construct an asymptotic 95\% confidence interval for $g(x)$ (for a single $x$).

(e) Assume $p=2$. Describe how to estimate $g(x)$ imposing the constraint that $m(x)$ is concave.

(f) Assume $p=2$. Describe how to estimate $g(x)$ imposing the constraint that $m(u)$ is increasing on the region $u \in\left[x _ {L}, x _ {U}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume polynomial degree $p \ge 1$ (at $p = 0$, $g(x) \equiv 0$ is degenerate), $𝔼[Y^{4}] \lt \infty$, finite ${4}p$-th regressor moment $𝔼[X^{4p}] \lt \infty$ (so the stacked basis $Z := (1, X, \dots, X^{p})^{\prime} \in ℝ^{p+1}$ satisfies $𝔼\Vert Z\Vert^{4} \lt \infty$), support of $X$ containing at least $p + 1$ distinct points in $ℝ$ (so $𝔼[ZZ^{\prime}] \gt 0$ and $(\beta _ {0}, \dots, \beta _ {p})^{\prime}$ is uniquely identified), and $𝔼[ZZ^{\prime}e^{2}] \gt 0$ so the asymptotic variance of $\widehat{g}(x)$ in parts (c)–(d) is strictly positive at every $x \in ℝ$; in part (f), assume $-\infty \lt x _ {L} \le x _ {U} \lt \infty$.

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1194-1217; manuscript p. 220.

---

### Exercise 8.21

**Depends on:** Definition (8.2 constrained least squares), Definition (8.8 efficient minimum distance estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.21** Take the linear model with restrictions $Y=X^{\prime} \beta+e$ with $𝔼[X e]=0$ and $𝑹^{\prime} \beta=𝒄$. Consider three estimators for $\beta$:

- $\widehat{\beta}$ the unconstrained least squares estimator
- $\widetilde{\beta}$ the constrained least squares estimator
- $\bar{\beta}$ the constrained efficient minimum distance estimator

For the three estimator define the residuals $\widehat{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta}, \widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta}, \bar{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \bar{\beta}$, and variance estimators $\widehat{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}, \widetilde{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n} \widetilde{e} _ {i}^{2}$, and $\bar{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n} \bar{e} _ {i}^{2}$.

(a) As $\bar{\beta}$ is the most efficient estimator and $\widehat{\beta}$ the least, do you expect $\bar{\sigma}^{2}\lt\widetilde{\sigma}^{2}\lt\widehat{\sigma}^{2}$ in large samples?

(b) Consider the statistic

$$
    T _ {n}=\widehat{\sigma}^{-2} \sum _ {i=1}^{n}\left(\widehat{e} _ {i}-\widetilde{e} _ {i}\right)^{2} .
$$

Find the asymptotic distribution for $T _ {n}$ when $𝑹^{\prime} \beta=𝒄$ is true.

(c) Does the result of the previous question simplify when the error $e _ {i}$ is homoskedastic?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume i.i.d. observations $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ satisfying `Assumption 7.2` ($𝔼[Y^{4}] \lt \infty$, $𝔼\Vert X\Vert^{4} \lt \infty$, $𝑸 _ {XX} = 𝔼[XX^{\prime}] \gt 0$), full constraint rank $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ ($1 \le q \le k$), strict error-variance positivity $\sigma^{2} = 𝔼[e^{2}] \gt 0$ (so $\widehat{\sigma}^{-2}$ is well-defined w.p.a. 1 in part (b)), and $\Omega = 𝔼[XX^{\prime}e^{2}] \gt 0$ with $\widehat{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ so $\bar{\beta}$ is well-defined w.p.a. 1; in part (c), interpret homoskedasticity as $𝔼[e^{2} \mid X] = \sigma^{2}$ (or $\mathop{\mathrm{cov}}\nolimits(XX^{\prime}, e^{2}) = 0$).

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1219-1235; manuscript p. 220.

---

### Exercise 8.22

**Depends on:** Definition (8.2 constrained least squares)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 8.22** Take the linear model $Y=X _ {1} \beta _ {1}+X _ {2} \beta _ {2}+e$ with $𝔼[X e]=0$. Consider the restriction $\frac{\beta _ {1}}{\beta _ {2}}=2$.

(a) Find an explicit expression for the CLS estimator $\widetilde{\beta}=\left(\widetilde{\beta} _ {1}, \widetilde{\beta} _ {2}\right)$ of $\beta=\left(\beta _ {1}, \beta _ {2}\right)$ under the restriction. Your answer should be specific to the restriction. It should not be a generic formula for an abstract general restriction.

(b) Derive the asymptotic distribution of $\widetilde{\beta} _ {1}$ under the assumption that the restriction is true.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume scalar regressors $X = (X _ {1}, X _ {2})^{\prime} \in ℝ^{2}$, i.i.d. observations $(Y _ {i}, X _ {1i}, X _ {2i}) _ {i=1}^{n}$ satisfying `Assumption 7.2` ($𝔼[Y^{4}] \lt \infty$, $𝔼\Vert X\Vert^{4} \lt \infty$, $𝑸 _ {XX} = 𝔼[XX^{\prime}] \gt 0$, with full sample rank $\mathop{\mathrm{rank}}\nolimits(𝑿) = 2$), and either interpret the restriction on its closed linear extension $\beta _ {1} - 2\beta _ {2} = 0$ or assume the true parameter satisfies $\beta _ {2} \ne 0$ (since the literal ratio $\beta _ {1}/\beta _ {2} = 2$ excludes the origin $(0, 0)^{\prime}$, leaving the feasible set non-closed if the constrained line minimizer hits $\widetilde{\beta} _ {2} = 0$).

**Note.** Section 8.17 Exercises. Source passage: Ch_08/Ch_08.md, lines 1237-1241; manuscript p. 220.
