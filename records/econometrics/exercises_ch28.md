<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch28.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 12 entries (12 Exercise); 12 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 28.1

**Depends on:** Definition (28.2 weighted mean-squared error)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.1** Verify equations (28.1)-(28.2).

**Referenced equations:**

$$
    \begin{aligned}
    & \text { wmse }[\widehat{\theta}]=K  \qquad (28.1)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \text { wmse }[\widetilde{\theta}]=\theta^{\prime} 𝑽^{-1} \theta \stackrel{\text { def }}{=} \lambda . \qquad (28.2)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $K \ge 1$, $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, unbiasedness $𝔼[\widehat{\theta}] = \theta$, symmetric positive definiteness $𝑽 = \mathop{\mathrm{var}}\nolimits[\widehat{\theta}] \gt 0$ (so $𝑽^{-1}$ exists), $\widetilde{\theta} = 0$, and weight matrix $𝑾 = 𝑽^{-1}$ as set in `Definition (28.2 weighted mean-squared error)`.

**Note.** Asks for a proof of Result (28.2 WMSE under exclusion restriction). Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1932-1932; manuscript p. 920.

---

### Exercise 28.2

**Depends on:** Definition (28.6 Mallows criterion)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.2** Find the Mallows criterion for the weighted least squares estimator of a linear regression $Y _ {i}=X _ {i}^{\prime} \beta+e _ {i}$ with weights $\omega _ {i}$ (assume conditional homoskedasticity).

**Referenced equations:**

$$
    C _ {p}=\widehat{𝒆}^{\prime} \widehat{𝒆}+2 \widetilde{\sigma}^{2} \mathop{\mathrm{tr}}\nolimits(𝑨) \qquad (28.14)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the weights $\omega _ {1}, \dots, \omega _ {n} \gt 0$ are $\sigma(𝑿)$-measurable (depending on $𝑿$ only), the weighted Gram matrix satisfies $\sum _ {i=1}^{n}\omega _ {i}X _ {i}X _ {i}^{\prime} \gt 0$ ($K \le n$, where $X _ {i} \in ℝ^{K}$) so the WLS estimator and its linear smoother matrix $𝑨$ are uniquely defined (specifying whether $\omega _ {i}$ enters the objective as $\sum _ {i=1}^{n}\omega _ {i}(Y _ {i} - X _ {i}^{\prime}\beta)^{2}$ or via rescaled observations $(\omega _ {i}Y _ {i}, \omega _ {i}X _ {i})$ as in Section 7.15), and the errors satisfy $𝔼[𝒆 \mid 𝑿] = 0$ and $𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ with an unbiased (or given) variance estimator $\widetilde{\sigma}^{2}$.

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1934-1934; manuscript p. 920.

---

### Exercise 28.3

**Depends on:** Definition (28.2 linear regression BIC AIC and CV), Result (28.11 AIC and BIC selection via likelihood ratio statistic), Procedure (28.15 backward stepwise regression)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.3** Backward Stepwise Regression. Verify the claim that for the case of AIC selection, step (b) of the algorithm can be implemented by calculating the classical (homoskedastic) t-ratio for each active regressor and find the regressor with the smallest absolute t-ratio.

**Referenced equations:**

$$
    \mathrm{AIC}=n+n \log \left(2 \pi \widehat{\sigma}^{2}\right)+2 K . \qquad (28.4)
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: Use the relationship between likelihood ratio and F statistics and the equality between F and Wald statistics to show that for tests on one coefficient the smallest change in the AIC is identical to identifying the smallest squared t statistic.

**Note (addendum).** Mathematical completion (problem hypotheses): At step (a) of `Procedure (28.15 backward stepwise regression)`, assume the active regressor matrix $𝑿 _ {𝒜} \in ℝ^{n \times p}$ ($1 \le p \lt n$) has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {𝒜}) = p$ and strictly positive residual sum of squares $\mathop{\mathrm{SSE}}\nolimits(𝒜) = \widehat{𝒆}^{\prime}\widehat{𝒆} \gt 0$, so the classical homoskedastic variance estimator $s^{2} = \mathop{\mathrm{SSE}}\nolimits(𝒜)/(n - p) \gt 0$, every single-regressor homoskedastic $t$-ratio, and the unknown-variance regression $\mathrm{AIC}$ (28.4) are finite and well-defined.

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1936-1936; manuscript p. 920.

---

### Exercise 28.4

**Depends on:** Definition (28.2 linear regression BIC AIC and CV), Procedure (28.15 forward stepwise regression)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.4** Forward Stepwise Regression. Verify the claim that for the case of AIC selection, step (b) of the algorithm can be implemented by identifying the regressor in the inactive set with the greatest absolute correlation with the residual from step (a).

**Referenced equations:**

$$
    \mathrm{AIC}=n+n \log \left(2 \pi \widehat{\sigma}^{2}\right)+2 K . \qquad (28.4)
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: This is challenging. First show that the goal is to find the regressor which will most decrease SSE $=\widehat{𝒆}^{\prime} \widehat{𝒆}=\Vert\widehat{𝒆}\Vert^{2}$. Use a geometric argument to show that the regressor most parallel to $\widehat{𝒆}$ will most decreases $\Vert\widehat{𝒆}\Vert$. Show that this regressor has the greatest absolute correlation with $\widehat{𝒆}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the current active design $𝑿 _ {𝒜} \in ℝ^{n \times p}$ ($0 \le p \le n - 2$) has full column rank $p$ with residual $\widehat{𝒆} = 𝑴 _ {𝒜}𝒀 \ne 0$, an intercept is included in $𝒜$ when $p \ge 1$ (so $\widehat{𝒆}$ has sample mean zero, matching the sample correlation denominator), and—crucially for $p \ge 1$—each candidate inactive regressor $Z _ {j}$ is first residualized against the active set ($\widetilde{Z} _ {j} := 𝑴 _ {𝒜}Z _ {j} \ne 0$, i.e. partial correlation given $𝑿 _ {𝒜}$, or equivalently all $\widetilde{Z} _ {j}$ are standardized to common norm; without residualizing $Z _ {j}$ on $𝑿 _ {𝒜}$, differing multiple correlations $R _ {Z _ {j} \mid 𝒜}^{2}$ alter $\Vert 𝑴 _ {𝒜}Z _ {j}\Vert$ and the claim holds literally only at the initial step when $𝒜$ contains at most an intercept; cf. Hastie, Tibshirani, and Friedman (2009, Section 3.3.2)).

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1940-1940; manuscript p. 920.

**Note (references).** (1) Hastie, Trevor, Robert Tibshirani, and Jerome Friedman (2009): *The Elements of Statistical Learning: Data Mining, Inference, and Prediction*, Second Edition, Springer. · [DOI 10.1007/978-0-387-84858-7](https://doi.org/10.1007/978-0-387-84858-7) · [ISBN 978-0-387-84857-0](https://openlibrary.org/isbn/0387848576)

---

### Exercise 28.5

**Depends on:** Definition (28.16 post-model-selection estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.5** An economist estimates several models and reports a single selected specification, stating that "the other specifications had insignificant coefficients". How should we interpret the reported parameter estimates and t-ratios?

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1944-1944; manuscript p. 920.

---

### Exercise 28.6

**Depends on:** Definition (28.2 weighted mean-squared error)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.6** Verify Theorem 28.11, including (28.21), (28.22), and (28.23).

**Referenced equations:**

$$
    \begin{aligned}
    & \text { wmse }[\widetilde{\theta}]=\theta^{\prime} 𝑽^{-1} \theta \stackrel{\text { def }}{=} \lambda . \qquad (28.2)
    \end{aligned}
$$

$$
    \mathop{\mathrm{bias}}\nolimits[\widetilde{\theta}]=𝔼[\widetilde{\theta}]-\theta=-w \theta, \qquad (28.21)
$$

$$
    \mathop{\mathrm{var}}\nolimits[\tilde{\theta}]=(1-w)^{2} 𝑽, \qquad (28.22)
$$

$$
    \mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]=K(1-w)^{2}+w^{2} \lambda \qquad (28.23)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $K \ge 1$, $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, $𝔼[\widehat{\theta}] = \theta$, $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}] = 𝑽 \gt 0$ (symmetric positive definite so $𝑽^{-1}$ exists and $\lambda = \theta^{\prime}𝑽^{-1}\theta \ge 0$), weight matrix $𝑾 = 𝑽^{-1}$, and deterministic scalar shrinkage weight $w$ (distinguishing unconstrained $w \in ℝ$ from $w \in [0, 1]$ in part 1 when $\lambda \lt K$).

**Note.** Asks for a proof of Theorem 28.11 and Result (28.19 bias variance and WMSE of linear shrinkage estimator). Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1946-1946; manuscript p. 920.

---

### Exercise 28.7

**Depends on:** Definition (28.2 weighted mean-squared error), Theorem 28.11

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.7** Under the assumptions of Theorem 28.11, show that $\widehat{\lambda}=\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}-K$ is an unbiased estimator of $\lambda=\theta^{\prime} 𝑽^{-1} \theta$.

**Referenced equations:**

$$
    \begin{aligned}
    & \text { wmse }[\widetilde{\theta}]=\theta^{\prime} 𝑽^{-1} \theta \stackrel{\text { def }}{=} \lambda . \qquad (28.2)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $K \ge 1$, $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, unbiasedness $𝔼[\widehat{\theta}] = \theta$, and symmetric positive definiteness $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}] = 𝑽 \gt 0$ so $𝑽^{-1}$ exists and $𝔼[\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta}]$ is finite.

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1948-1948; manuscript p. 920.

---

### Exercise 28.8

**Depends on:** Definition (28.2 weighted mean-squared error), Definition (28.23 restricted James-Stein shrinkage estimator), Theorem 28.12

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.8** Prove Theorem 28.14 for the simpler case of the unadjusted (not positive part) Stein estimator $\widetilde{\theta}, 𝑽=𝑰 _ {K}$ and $r=0$.

Extra challenge: Show under these assumptions that

$$
    \begin{aligned}
    \text { wmse }[\tilde{\theta}] & =K-(q-2)^{2} J _ {q}\left(\lambda _ {R}\right) \cr
    \lambda _ {𝑹} & =\theta^{\prime} 𝑹\left(𝑹^{\prime} 𝑹\right)^{-1} 𝑹^{\prime} \theta .
    \end{aligned}
$$

**Note (printed slip).** The extra-challenge display uses the symbol $J _ q(\lambda _ R)$ without defining it in Chapter 28 (denoting $𝔼[Q _ q^{-1}]$ for $Q _ q\sim\chi _ q^2(\lambda _ {𝑹})$, cf. Theorem 28.12) and writes unbolded subscript $R$ in $\lambda _ R$ on the first line alongside bold $𝑹$ in $\lambda _ {𝑹}$ on the second line.

**Note (addendum).** Mathematical completion (problem hypotheses): Complementing the printed-slip note ($J _ {q}(\lambda _ {𝑹}) := 𝔼[Q _ {q}^{-1}]$ for $Q _ {q} \sim \chi _ {q}^{2}(\lambda _ {𝑹}){}$), assume $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑰 _ {K})$, $𝑹 \in ℝ^{K \times q}$ has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ with $2 \lt q \le K$ (so $𝑹^{\prime}𝑹 \gt 0$ is invertible), $𝑾 = 𝑰 _ {K}$, define the unadjusted restricted Stein estimator as $\widetilde{\theta} := \widehat{\theta} - \frac{q - 2}{\Vert\widehat{\theta} - \widehat{\theta} _ {𝑹}\Vert^{2}}(\widehat{\theta} - \widehat{\theta} _ {𝑹})$ where $\widehat{\theta} _ {𝑹} = (𝑰 _ {K} - 𝑹(𝑹^{\prime}𝑹)^{-1}𝑹^{\prime})\widehat{\theta}$, and read the dominance claim of `Theorem 28.14` for $\widetilde{\theta}$ as $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] \lt \mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}] = K$.

**Note.** Asks for a proof of a special case of Theorem 28.14 (for the unadjusted restricted Stein estimator $\widetilde{\theta}$ with $𝑽=𝑰 _ K$ and $𝒓=0$). Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1950-1959; manuscript p. 920.

---

### Exercise 28.9

**Depends on:** Definition (28.2 weighted mean-squared error), Definition (28.26 model averaging estimator and equal weighting)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.9** Suppose you have two unbiased estimators $\widehat{\theta} _ {1}$ and $\widehat{\theta} _ {2}$ of a parameter vector $\widehat{\theta}$ with covariance matrices $𝑽 _ {1}$ and $𝑽 _ {2}$. Take the goal of minimizing the unweighted mean squared error, e.g. $\mathop{\mathrm{tr}}\nolimits 𝑽 _ {1}$ for $\widehat{\theta} _ {1}$. Assume that $\widehat{\theta} _ {1}$ and $\widehat{\theta} _ {2}$ are uncorrelated.

(a) Show that the optimal weighted average estimator equals

$$
    \frac{\frac{1}{\mathop{\mathrm{tr}}\nolimits 𝑽 _ {1}} \widehat{\theta} _ {1}+\frac{1}{\mathop{\mathrm{tr}}\nolimits 𝑽 _ {2}} \widehat{\theta} _ {2}}{\frac{1}{\mathop{\mathrm{tr}}\nolimits 𝑽 _ {1}}+\frac{1}{\mathop{\mathrm{tr}}\nolimits 𝑽 _ {2}}} .
$$

(b) Generalize to the case of $M$ unbiased uncorrelated estimators.
(c) Interpret the formulae.

**Referenced equations:**

$$
    \widehat{\theta}(w)=\sum _ {m=1}^{M} w _ {m} \widehat{\theta} _ {m} . \qquad (28.29)
$$

**Note (printed slip).** The opening sentence prints 'unbiased estimators $\widehat{\theta} _ 1$ and $\widehat{\theta} _ 2$ of a parameter vector $\widehat{\theta}$'; read 'of a parameter vector $\theta$'.

**Note (addendum).** Mathematical completion (problem hypotheses): Complementing the printed-slip note ($\theta$ for $\widehat{\theta}$), assume $𝔼\Vert\widehat{\theta} _ {m}\Vert^{2} \lt \infty$, $𝔼[\widehat{\theta} _ {m}] = \theta$, $\mathop{\mathrm{cov}}\nolimits(\widehat{\theta} _ {m}, \widehat{\theta} _ {\ell}) = 0$ for all $m \ne \ell$, *strict positivity* $\mathop{\mathrm{tr}}\nolimits(𝑽 _ {m}) \gt 0$ for all $m = 1, \dots, M$ (so $1/\mathop{\mathrm{tr}}\nolimits(𝑽 _ {m})$ is finite), and that minimization is performed over deterministic weights $w = (w _ {1}, \dots, w _ {M})^{\prime}$ subject to the affine unbiasedness constraint $\sum _ {m=1}^{M}w _ {m} = 1$ (without $\sum _ {m=1}^{M}w _ {m} = 1$, minimizing unweighted MSE depends on $\Vert\theta\Vert^{2}$ via shrinkage toward zero as in `Theorem 28.11`).

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1961-1968; manuscript p. 920.

---

### Exercise 28.10

**Depends on:** Definition 28.4, Definition (28.28 Mallows model averaging estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.10** You estimate $M$ linear regressions $Y=X _ {m}^{\prime} \beta _ {m}+e _ {m}$ by least squares. Let $\widehat{Y} _ {m i}=X _ {m i}^{\prime} \widehat{\beta} _ {m}$ be the fitted values.

(a) Show that the Mallows averaging criterion is the same as

$$
    \sum _ {i=1}^{n}\left(Y _ {i}-w _ {1} \widehat{Y} _ {1 i}-w _ {2} \widehat{Y} _ {2 i}-\cdots-w _ {M} \widehat{Y} _ {M i}\right)^{2}+2 \sigma^{2} \sum _ {m=1}^{M} w _ {m} k _ {m} .
$$

(b) Assume the models are nested with $M$ the largest model. If the previous criterion were minimized over $w$ in the probability simplex but the penalty was omitted, what would be the solution? (What would be the minimizing weight vector?)

**Referenced equations:**

$$
    \widehat{w} _ {\mathrm{mma}}=\underset{w \in 𝒮}{\mathop{\mathrm{argmin}}\nolimits} C(w) . \qquad (28.30)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume each candidate design matrix $𝑿 _ {m} \in ℝ^{n \times k _ {m}}$ ($m = 1, \dots, M$, where $k _ {m}$ corresponds to $K _ {m}$ in Section 28.28) has full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {m}) = k _ {m} \le n$, read $\sigma^{2}$ in part (a) as matching $\widetilde{\sigma}^{2}$ in `Definition (28.28 Mallows model averaging estimator)` (known $\sigma^{2}$ or preliminary $\widetilde{\sigma}^{2}$), and in part (b) note that $w = e _ {M} = (0, \dots, 0, 1)^{\prime} \in 𝒮$ is always a global minimizer of the unpenalized criterion on $𝒮$ when $\mathop{\mathrm{col}}\nolimits(𝑿 _ {1}) \subseteq \dots \subseteq \mathop{\mathrm{col}}\nolimits(𝑿 _ {M})$, and is the *unique* minimizer on $𝒮$ if and only if $\widehat{𝒀} _ {M} \notin \mathop{\mathrm{conv}}\nolimits\lbrace\widehat{𝒀} _ {1}, \dots, \widehat{𝒀} _ {M-1}\rbrace$ (for nested models with $\mathop{\mathrm{col}}\nolimits(𝑿 _ {M-1}) \subsetneq \mathop{\mathrm{col}}\nolimits(𝑿 _ {M})$, iff $\widehat{𝒀} _ {M} \ne \widehat{𝒀} _ {M-1}$).

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1970-1976; manuscript p. 921.

---

### Exercise 28.11

**Depends on:** Definition (28.29 Jackknife Model Averaging estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.11** You estimate $M$ linear regressions $Y=X _ {m}^{\prime} \beta _ {m}+e _ {m}$ by least squares. Let $\widetilde{Y} _ {m i}=X _ {m i}^{\prime} \widehat{\beta} _ {m(-i)}$ be the predicted values from the leave-one-out regressions. Show that the JMA criterion equals

$$
    \sum _ {i=1}^{n}\left(Y _ {i}-w _ {1} \widetilde{Y} _ {1 i}-w _ {2} \widetilde{Y} _ {2 i}-\cdots-w _ {M} \widetilde{Y} _ {M i}\right)^{2} .
$$

**Referenced equations:**

$$
    \widehat{w} _ {\text {jma }}=\underset{w \in 𝒮}{\mathop{\mathrm{argmin}}\nolimits} \mathrm{CV}(w) . \qquad (28.31)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume every leave-one-out design matrix $𝑿 _ {m(-i)}$ has full column rank $k _ {m}$ (equivalently $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {m}) = k _ {m} \le n$ and leverage $h _ {m,ii} \lt 1$) for all $i = 1, \dots, n$ and $m = 1, \dots, M$ so $\widetilde{Y} _ {mi}$ is uniquely defined, and assume the weight vector satisfies $w \in 𝒮$—specifically the unit-sum constraint $\sum _ {m=1}^{M}w _ {m} = 1$ (`Definition 28.4`, with $w _ {m} \ge 0$ per its printed-slip note)—which is required to equate $\sum _ {m=1}^{M}w _ {m}\widetilde{e} _ {mi}$ with $Y _ {i} - \sum _ {m=1}^{M}w _ {m}\widetilde{Y} _ {mi}$.

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1978-1982; manuscript p. 921.

---

### Exercise 28.12

**Depends on:** Definition (28.2 linear regression BIC AIC and CV), Definition (28.8 leave-one-out cross-validation criterion), Definition (28.14 Focused Information Criterion), Example (Section 28.18 Empirical Illustration)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.12** Using the `cps09mar` dataset perform an analysis similar to that presented in Section 28.18 but instead use the sub-sample of Hispanic women. This sample has 3003 observations. Which models are selected by BIC, AIC, CV and FIC? (The precise information criteria you examine may be limited depending on your software.) How do you interpret the results? Which model/estimate would you select as your preferred choice?

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1984-1984; manuscript p. 921.
