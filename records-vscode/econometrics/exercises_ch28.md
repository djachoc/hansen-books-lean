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
& \text { wmse }[\widehat{\theta}]=K  \tag{28.1}
\end{aligned}
$$

$$
\begin{aligned}
& \text { wmse }[\widetilde{\theta}]=\theta^{\prime} \boldsymbol{V}^{-1} \theta \stackrel{\text { def }}{=} \lambda . \tag{28.2}
\end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $K \ge 1$, $\mathbb{E}\|\widehat{\theta}\|^{2} < \infty$, unbiasedness $\mathbb{E}[\widehat{\theta}] = \theta$, symmetric positive definiteness $\boldsymbol{V} = \operatorname{var}[\widehat{\theta}] > 0$ (so $\boldsymbol{V}^{-1}$ exists), $\widetilde{\theta} = 0$, and weight matrix $\boldsymbol{W} = \boldsymbol{V}^{-1}$ as set in `Definition (28.2 weighted mean-squared error)`.

**Note.** Asks for a proof of Result (28.2 WMSE under exclusion restriction). Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1932-1932; manuscript p. 920.

---

### Exercise 28.2

**Depends on:** Definition (28.6 Mallows criterion)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.2** Find the Mallows criterion for the weighted least squares estimator of a linear regression $Y_{i}=X_{i}^{\prime} \beta+e_{i}$ with weights $\omega_{i}$ (assume conditional homoskedasticity).

**Referenced equations:**

$$
C_{p}=\widehat{\boldsymbol{e}}^{\prime} \widehat{\boldsymbol{e}}+2 \widetilde{\sigma}^{2} \operatorname{tr}(\boldsymbol{A}) \tag{28.14}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the weights $\omega_{1}, \dots, \omega_{n} > 0$ are $\sigma(\boldsymbol{X})$-measurable (depending on $\boldsymbol{X}$ only), the weighted Gram matrix satisfies $\sum_{i=1}^{n}\omega_{i}X_{i}X_{i}^{\prime} > 0$ ($K \le n$, where $X_{i} \in \mathbb{R}^{K}$) so the WLS estimator and its linear smoother matrix $\boldsymbol{A}$ are uniquely defined (specifying whether $\omega_{i}$ enters the objective as $\sum_{i=1}^{n}\omega_{i}(Y_{i} - X_{i}^{\prime}\beta)^{2}$ or via rescaled observations $(\omega_{i}Y_{i}, \omega_{i}X_{i})$ as in Section 7.15), and the errors satisfy $\mathbb{E}[\boldsymbol{e} \mid \boldsymbol{X}] = 0$ and $\mathbb{E}[\boldsymbol{e}\boldsymbol{e}^{\prime} \mid \boldsymbol{X}] = \sigma^{2}\boldsymbol{I}_{n}$ with an unbiased (or given) variance estimator $\widetilde{\sigma}^{2}$.

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1934-1934; manuscript p. 920.

---

### Exercise 28.3

**Depends on:** Definition (28.2 linear regression BIC AIC and CV), Result (28.11 AIC and BIC selection via likelihood ratio statistic), Procedure (28.15 backward stepwise regression)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.3** Backward Stepwise Regression. Verify the claim that for the case of AIC selection, step (b) of the algorithm can be implemented by calculating the classical (homoskedastic) t-ratio for each active regressor and find the regressor with the smallest absolute t-ratio.

**Referenced equations:**

$$
\mathrm{AIC}=n+n \log \left(2 \pi \widehat{\sigma}^{2}\right)+2 K . \tag{28.4}
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: Use the relationship between likelihood ratio and F statistics and the equality between F and Wald statistics to show that for tests on one coefficient the smallest change in the AIC is identical to identifying the smallest squared t statistic.

**Note (addendum).** Mathematical completion (problem hypotheses): At step (a) of `Procedure (28.15 backward stepwise regression)`, assume the active regressor matrix $\boldsymbol{X}_{\mathcal{A}} \in \mathbb{R}^{n \times p}$ ($1 \le p < n$) has full column rank $\operatorname{rank}(\boldsymbol{X}_{\mathcal{A}}) = p$ and strictly positive residual sum of squares $\operatorname{SSE}(\mathcal{A}) = \widehat{\boldsymbol{e}}^{\prime}\widehat{\boldsymbol{e}} > 0$, so the classical homoskedastic variance estimator $s^{2} = \operatorname{SSE}(\mathcal{A})/(n - p) > 0$, every single-regressor homoskedastic $t$-ratio, and the unknown-variance regression $\mathrm{AIC}$ (28.4) are finite and well-defined.

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1936-1936; manuscript p. 920.

---

### Exercise 28.4

**Depends on:** Definition (28.2 linear regression BIC AIC and CV), Procedure (28.15 forward stepwise regression)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.4** Forward Stepwise Regression. Verify the claim that for the case of AIC selection, step (b) of the algorithm can be implemented by identifying the regressor in the inactive set with the greatest absolute correlation with the residual from step (a).

**Referenced equations:**

$$
\mathrm{AIC}=n+n \log \left(2 \pi \widehat{\sigma}^{2}\right)+2 K . \tag{28.4}
$$

**Hint (unverified, from source exercise, not a proof):**
Hint: This is challenging. First show that the goal is to find the regressor which will most decrease SSE $=\widehat{\boldsymbol{e}}^{\prime} \widehat{\boldsymbol{e}}=\|\widehat{\boldsymbol{e}}\|^{2}$. Use a geometric argument to show that the regressor most parallel to $\widehat{\boldsymbol{e}}$ will most decreases $\|\widehat{\boldsymbol{e}}\|$. Show that this regressor has the greatest absolute correlation with $\widehat{\boldsymbol{e}}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the current active design $\boldsymbol{X}_{\mathcal{A}} \in \mathbb{R}^{n \times p}$ ($0 \le p \le n - 2$) has full column rank $p$ with residual $\widehat{\boldsymbol{e}} = \boldsymbol{M}_{\mathcal{A}}\boldsymbol{Y} \ne 0$, an intercept is included in $\mathcal{A}$ when $p \ge 1$ (so $\widehat{\boldsymbol{e}}$ has sample mean zero, matching the sample correlation denominator), and—crucially for $p \ge 1$—each candidate inactive regressor $Z_{j}$ is first residualized against the active set ($\widetilde{Z}_{j} := \boldsymbol{M}_{\mathcal{A}}Z_{j} \ne 0$, i.e. partial correlation given $\boldsymbol{X}_{\mathcal{A}}$, or equivalently all $\widetilde{Z}_{j}$ are standardized to common norm; without residualizing $Z_{j}$ on $\boldsymbol{X}_{\mathcal{A}}$, differing multiple correlations $R_{Z_{j} \mid \mathcal{A}}^{2}$ alter $\|\boldsymbol{M}_{\mathcal{A}}Z_{j}\|$ and the claim holds literally only at the initial step when $\mathcal{A}$ contains at most an intercept; cf. Hastie, Tibshirani, and Friedman (2009, Section 3.3.2)).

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
& \text { wmse }[\widetilde{\theta}]=\theta^{\prime} \boldsymbol{V}^{-1} \theta \stackrel{\text { def }}{=} \lambda . \tag{28.2}
\end{aligned}
$$

$$
\operatorname{bias}[\widetilde{\theta}]=\mathbb{E}[\widetilde{\theta}]-\theta=-w \theta, \tag{28.21}
$$

$$
\operatorname{var}[\tilde{\theta}]=(1-w)^{2} \boldsymbol{V}, \tag{28.22}
$$

$$
\operatorname{wmse}[\widetilde{\theta}]=K(1-w)^{2}+w^{2} \lambda \tag{28.23}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $K \ge 1$, $\mathbb{E}\|\widehat{\theta}\|^{2} < \infty$, $\mathbb{E}[\widehat{\theta}] = \theta$, $\operatorname{var}[\widehat{\theta}] = \boldsymbol{V} > 0$ (symmetric positive definite so $\boldsymbol{V}^{-1}$ exists and $\lambda = \theta^{\prime}\boldsymbol{V}^{-1}\theta \ge 0$), weight matrix $\boldsymbol{W} = \boldsymbol{V}^{-1}$, and deterministic scalar shrinkage weight $w$ (distinguishing unconstrained $w \in \mathbb{R}$ from $w \in [0, 1]$ in part 1 when $\lambda < K$).

**Note.** Asks for a proof of Theorem 28.11 and Result (28.19 bias variance and WMSE of linear shrinkage estimator). Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1946-1946; manuscript p. 920.

---

### Exercise 28.7

**Depends on:** Definition (28.2 weighted mean-squared error), Theorem 28.11

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.7** Under the assumptions of Theorem 28.11, show that $\widehat{\lambda}=\widehat{\theta}^{\prime} \boldsymbol{V}^{-1} \widehat{\theta}-K$ is an unbiased estimator of $\lambda=\theta^{\prime} \boldsymbol{V}^{-1} \theta$.

**Referenced equations:**

$$
\begin{aligned}
& \text { wmse }[\widetilde{\theta}]=\theta^{\prime} \boldsymbol{V}^{-1} \theta \stackrel{\text { def }}{=} \lambda . \tag{28.2}
\end{aligned}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $K \ge 1$, $\mathbb{E}\|\widehat{\theta}\|^{2} < \infty$, unbiasedness $\mathbb{E}[\widehat{\theta}] = \theta$, and symmetric positive definiteness $\operatorname{var}[\widehat{\theta}] = \boldsymbol{V} > 0$ so $\boldsymbol{V}^{-1}$ exists and $\mathbb{E}[\widehat{\theta}^{\prime}\boldsymbol{V}^{-1}\widehat{\theta}]$ is finite.

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1948-1948; manuscript p. 920.

---

### Exercise 28.8

**Depends on:** Definition (28.2 weighted mean-squared error), Definition (28.23 restricted James-Stein shrinkage estimator), Theorem 28.12

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.8** Prove Theorem 28.14 for the simpler case of the unadjusted (not positive part) Stein estimator $\widetilde{\theta}, \boldsymbol{V}=\boldsymbol{I}_{K}$ and $r=0$.

Extra challenge: Show under these assumptions that

$$
\begin{aligned}
\text { wmse }[\tilde{\theta}] & =K-(q-2)^{2} J_{q}\left(\lambda_{R}\right) \\
\lambda_{\boldsymbol{R}} & =\theta^{\prime} \boldsymbol{R}\left(\boldsymbol{R}^{\prime} \boldsymbol{R}\right)^{-1} \boldsymbol{R}^{\prime} \theta .
\end{aligned}
$$

**Note (printed slip).** The extra-challenge display uses the symbol $J_q(\lambda_R)$ without defining it in Chapter 28 (denoting $\mathbb{E}[Q_q^{-1}]$ for $Q_q\sim\chi_q^2(\lambda_{\boldsymbol{R}})$, cf. Theorem 28.12) and writes unbolded subscript $R$ in $\lambda_R$ on the first line alongside bold $\boldsymbol{R}$ in $\lambda_{\boldsymbol{R}}$ on the second line.

**Note (addendum).** Mathematical completion (problem hypotheses): Complementing the printed-slip note ($J_{q}(\lambda_{\boldsymbol{R}}) := \mathbb{E}[Q_{q}^{-1}]$ for $Q_{q} \sim \chi_{q}^{2}(\lambda_{\boldsymbol{R}})$), assume $\widehat{\theta} \sim \mathrm{N}(\theta, \boldsymbol{I}_{K})$, $\boldsymbol{R} \in \mathbb{R}^{K \times q}$ has full column rank $\operatorname{rank}(\boldsymbol{R}) = q$ with $2 < q \le K$ (so $\boldsymbol{R}^{\prime}\boldsymbol{R} > 0$ is invertible), $\boldsymbol{W} = \boldsymbol{I}_{K}$, define the unadjusted restricted Stein estimator as $\widetilde{\theta} := \widehat{\theta} - \frac{q - 2}{\|\widehat{\theta} - \widehat{\theta}_{\boldsymbol{R}}\|^{2}}(\widehat{\theta} - \widehat{\theta}_{\boldsymbol{R}})$ where $\widehat{\theta}_{\boldsymbol{R}} = (\boldsymbol{I}_{K} - \boldsymbol{R}(\boldsymbol{R}^{\prime}\boldsymbol{R})^{-1}\boldsymbol{R}^{\prime})\widehat{\theta}$, and read the dominance claim of `Theorem 28.14` for $\widetilde{\theta}$ as $\operatorname{wmse}[\widetilde{\theta}] < \operatorname{wmse}[\widehat{\theta}] = K$.

**Note.** Asks for a proof of a special case of Theorem 28.14 (for the unadjusted restricted Stein estimator $\widetilde{\theta}$ with $\boldsymbol{V}=\boldsymbol{I}_K$ and $\boldsymbol{r}=0$). Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1950-1959; manuscript p. 920.

---

### Exercise 28.9

**Depends on:** Definition (28.2 weighted mean-squared error), Definition (28.26 model averaging estimator and equal weighting)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.9** Suppose you have two unbiased estimators $\widehat{\theta}_{1}$ and $\widehat{\theta}_{2}$ of a parameter vector $\widehat{\theta}$ with covariance matrices $\boldsymbol{V}_{1}$ and $\boldsymbol{V}_{2}$. Take the goal of minimizing the unweighted mean squared error, e.g. $\operatorname{tr} \boldsymbol{V}_{1}$ for $\widehat{\theta}_{1}$. Assume that $\widehat{\theta}_{1}$ and $\widehat{\theta}_{2}$ are uncorrelated.

(a) Show that the optimal weighted average estimator equals
$$
\frac{\frac{1}{\operatorname{tr} \boldsymbol{V}_{1}} \widehat{\theta}_{1}+\frac{1}{\operatorname{tr} \boldsymbol{V}_{2}} \widehat{\theta}_{2}}{\frac{1}{\operatorname{tr} \boldsymbol{V}_{1}}+\frac{1}{\operatorname{tr} \boldsymbol{V}_{2}}} .
$$
(b) Generalize to the case of $M$ unbiased uncorrelated estimators.
(c) Interpret the formulae.

**Referenced equations:**

$$
\widehat{\theta}(w)=\sum_{m=1}^{M} w_{m} \widehat{\theta}_{m} . \tag{28.29}
$$

**Note (printed slip).** The opening sentence prints 'unbiased estimators $\widehat{\theta}_1$ and $\widehat{\theta}_2$ of a parameter vector $\widehat{\theta}$'; read 'of a parameter vector $\theta$'.

**Note (addendum).** Mathematical completion (problem hypotheses): Complementing the printed-slip note ($\theta$ for $\widehat{\theta}$), assume $\mathbb{E}\|\widehat{\theta}_{m}\|^{2} < \infty$, $\mathbb{E}[\widehat{\theta}_{m}] = \theta$, $\operatorname{cov}(\widehat{\theta}_{m}, \widehat{\theta}_{\ell}) = 0$ for all $m \ne \ell$, *strict positivity* $\operatorname{tr}(\boldsymbol{V}_{m}) > 0$ for all $m = 1, \dots, M$ (so $1/\operatorname{tr}(\boldsymbol{V}_{m})$ is finite), and that minimization is performed over deterministic weights $w = (w_{1}, \dots, w_{M})^{\prime}$ subject to the affine unbiasedness constraint $\sum_{m=1}^{M}w_{m} = 1$ (without $\sum_{m=1}^{M}w_{m} = 1$, minimizing unweighted MSE depends on $\|\theta\|^{2}$ via shrinkage toward zero as in `Theorem 28.11`).

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1961-1968; manuscript p. 920.

---

### Exercise 28.10

**Depends on:** Definition 28.4, Definition (28.28 Mallows model averaging estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.10** You estimate $M$ linear regressions $Y=X_{m}^{\prime} \beta_{m}+e_{m}$ by least squares. Let $\widehat{Y}_{m i}=X_{m i}^{\prime} \widehat{\beta}_{m}$ be the fitted values.

(a) Show that the Mallows averaging criterion is the same as
$$
\sum_{i=1}^{n}\left(Y_{i}-w_{1} \widehat{Y}_{1 i}-w_{2} \widehat{Y}_{2 i}-\cdots-w_{M} \widehat{Y}_{M i}\right)^{2}+2 \sigma^{2} \sum_{m=1}^{M} w_{m} k_{m} .
$$
(b) Assume the models are nested with $M$ the largest model. If the previous criterion were minimized over $w$ in the probability simplex but the penalty was omitted, what would be the solution? (What would be the minimizing weight vector?)

**Referenced equations:**

$$
\widehat{w}_{\mathrm{mma}}=\underset{w \in \mathscr{S}}{\operatorname{argmin}} C(w) . \tag{28.30}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume each candidate design matrix $\boldsymbol{X}_{m} \in \mathbb{R}^{n \times k_{m}}$ ($m = 1, \dots, M$, where $k_{m}$ corresponds to $K_{m}$ in Section 28.28) has full column rank $\operatorname{rank}(\boldsymbol{X}_{m}) = k_{m} \le n$, read $\sigma^{2}$ in part (a) as matching $\widetilde{\sigma}^{2}$ in `Definition (28.28 Mallows model averaging estimator)` (known $\sigma^{2}$ or preliminary $\widetilde{\sigma}^{2}$), and in part (b) note that $w = e_{M} = (0, \dots, 0, 1)^{\prime} \in \mathscr{S}$ is always a global minimizer of the unpenalized criterion on $\mathscr{S}$ when $\operatorname{col}(\boldsymbol{X}_{1}) \subseteq \dots \subseteq \operatorname{col}(\boldsymbol{X}_{M})$, and is the *unique* minimizer on $\mathscr{S}$ if and only if $\widehat{\boldsymbol{Y}}_{M} \notin \operatorname{conv}\{\widehat{\boldsymbol{Y}}_{1}, \dots, \widehat{\boldsymbol{Y}}_{M-1}\}$ (for nested models with $\operatorname{col}(\boldsymbol{X}_{M-1}) \subsetneq \operatorname{col}(\boldsymbol{X}_{M})$, iff $\widehat{\boldsymbol{Y}}_{M} \ne \widehat{\boldsymbol{Y}}_{M-1}$).

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1970-1976; manuscript p. 921.

---

### Exercise 28.11

**Depends on:** Definition (28.29 Jackknife Model Averaging estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.11** You estimate $M$ linear regressions $Y=X_{m}^{\prime} \beta_{m}+e_{m}$ by least squares. Let $\widetilde{Y}_{m i}=X_{m i}^{\prime} \widehat{\beta}_{m(-i)}$ be the predicted values from the leave-one-out regressions. Show that the JMA criterion equals

$$
\sum_{i=1}^{n}\left(Y_{i}-w_{1} \widetilde{Y}_{1 i}-w_{2} \widetilde{Y}_{2 i}-\cdots-w_{M} \widetilde{Y}_{M i}\right)^{2} .
$$

**Referenced equations:**

$$
\widehat{w}_{\text {jma }}=\underset{w \in \mathscr{S}}{\operatorname{argmin}} \mathrm{CV}(w) . \tag{28.31}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume every leave-one-out design matrix $\boldsymbol{X}_{m(-i)}$ has full column rank $k_{m}$ (equivalently $\operatorname{rank}(\boldsymbol{X}_{m}) = k_{m} \le n$ and leverage $h_{m,ii} < 1$) for all $i = 1, \dots, n$ and $m = 1, \dots, M$ so $\widetilde{Y}_{mi}$ is uniquely defined, and assume the weight vector satisfies $w \in \mathscr{S}$—specifically the unit-sum constraint $\sum_{m=1}^{M}w_{m} = 1$ (`Definition 28.4`, with $w_{m} \ge 0$ per its printed-slip note)—which is required to equate $\sum_{m=1}^{M}w_{m}\widetilde{e}_{mi}$ with $Y_{i} - \sum_{m=1}^{M}w_{m}\widetilde{Y}_{mi}$.

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1978-1982; manuscript p. 921.

---

### Exercise 28.12

**Depends on:** Definition (28.2 linear regression BIC AIC and CV), Definition (28.8 leave-one-out cross-validation criterion), Definition (28.14 Focused Information Criterion), Example (Section 28.18 Empirical Illustration)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 28.12** Using the `cps09mar` dataset perform an analysis similar to that presented in Section 28.18 but instead use the sub-sample of Hispanic women. This sample has 3003 observations. Which models are selected by BIC, AIC, CV and FIC? (The precise information criteria you examine may be limited depending on your software.) How do you interpret the results? Which model/estimate would you select as your preferred choice?

**Note.** Section 28.33 Exercises. Source passage: Ch_28/Ch_28.md, lines 1984-1984; manuscript p. 921.
