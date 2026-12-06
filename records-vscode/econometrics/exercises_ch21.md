<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch21.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 9 entries (9 Exercise); 9 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 21.1

**Depends on:** Definition (21.2 sharp regression discontinuity design), Definition (21.3 cut-off conditional ATE and potential outcome CEFs), Definition (21.4 local linear sharp RDD estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.1 We have described the RDD when treatment occurs for $D=\mathbb{1}\{X \geq c\}$. Suppose instead that treatment occurs for $D=\mathbb{1}\{X \leq c\}$. Describe the differences (if any) involved in estimating the conditional ATE $\bar{\theta}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Y_{0}, Y_{1} \in L^{1}(\mathbb{P})$, versions $m_{0}(x) = \mathbb{E}[Y_{0} \mid X = x]$ and $m_{1}(x) = \mathbb{E}[Y_{1} \mid X = x]$ are continuous at $x = c$, $X$ has positive density/support on both $(c - \delta_{0}, c)$ and $(c, c + \delta_{0})$ (with $\mathbb{P}[X = c] = 0$, or tracking the weak-inequality convention $\{X_{i} \le c\}$ vs $\{X_{i} > c\}$ at $X_{i} = c$), and at least two distinct $X_{i}$ values receive positive kernel weight on each side of $c$.

**Note.** Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 357-357; manuscript p. 758.

---

### Exercise 21.2

**Depends on:** Definition (21.2 sharp regression discontinuity design), Definition (21.3 cut-off conditional ATE and potential outcome CEFs), Theorem 21.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.2 Suppose treatment occurs for $D=\mathbb{1}\left\{c_{1} \leq X \leq c_{2}\right\}$ where both $c_{1}$ and $c_{2}$ are in the interior of the support of $X$. What treatment effects are identified?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume strict ordering $c_{1} < c_{2}$ (if $c_{1} = c_{2}$ and $\mathbb{P}[X = c_{1}] = 0$, then $D = 0$ a.s. and no treated units exist), $Y_{0}, Y_{1} \in L^{1}(\mathbb{P})$, positive local support/density of $X$ on open neighborhoods of both $c_{1}$ and $c_{2}$, and continuity of $m_{0}(x) = \mathbb{E}[Y_{0} \mid X = x]$ and $m_{1}(x) = \mathbb{E}[Y_{1} \mid X = x]$ at both $x = c_{1}$ and $x = c_{2}$.

**Note.** Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 359-359; manuscript p. 758.

---

### Exercise 21.3

**Depends on:** Definition (21.2 sharp regression discontinuity design), Definition (21.3 cut-off conditional ATE and potential outcome CEFs)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.3 Show that (21.1) is obtained by taking the conditional expectation as described.

**Referenced equations:**

$$
m(x)=m_{0}(x) \mathbb{1}\{x<c\}+m_{1}(x) \mathbb{1}\{x \geq c\} . \tag{21.1}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y_{0}, Y_{1}, X)$ are measurable on $(\Omega, \mathcal{F}, \mathbb{P})$ with $\mathbb{E}|Y_{0}| < \infty$ and $\mathbb{E}|Y_{1}| < \infty$ so conditional expectations given $X$ exist in $L^{1}(\mathbb{P})$, and interpret pointwise equality at $X = x$ in (21.1) for $P_{X}$-a.e. $x$ (or for fixed regular versions $m_{0}(x), m_{1}(x)$).

**Note.** Asks for a verification of equation (21.1) in the proof of Theorem 21.1 from $Y = Y_{0}\mathbb{1}\{X < c\} + Y_{1}\mathbb{1}\{X \geq c\}$. Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 361-361; manuscript p. 758.

---

### Exercise 21.4

**Depends on:** Definition (21.4 local linear sharp RDD estimator), Definition (21.8 simple rectangular-kernel RDD estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.4 Explain why equation (21.4) estimated on the subsample for which $|X-c| \leq h$ is identical to a local linear regression with a Rectangular bandwidth.

**Referenced equations:**

$$
Y=\beta_{0}+\beta_{1} X+\beta_{3}(X-c) D+\theta D+e \tag{21.4}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Interpret "Rectangular bandwidth" as the unnormalized closed-support Rectangular kernel $K_{0}(u) = \frac{1}{2}\mathbb{1}\{|u| \le 1\}$ at bandwidth $h > 0$ (matching the weak inequality $|X_{i} - c| \le h$, or assume $\mathbb{P}[|X_{i} - c| = h] = 0$ when comparing with strict $|u| < 1$ or normalized Rectangular bandwidth $h/\sqrt{3}$), assume at least two distinct $X_{i}$ values lie in $[c - h, c)$ and at least two lie in $[c, c + h]$ so both estimators are uniquely defined, and compare the point estimator $\widehat{\theta}$.

**Note.** Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 363-363; manuscript p. 758.

---

### Exercise 21.5

**Depends on:** Example (21.2 Head Start application), Definition (21.8 simple rectangular-kernel RDD estimator), Example (21.8 Head Start simple RDD regression)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.5 Use the datafile LM2007 on the textbook webpage. Replicate the regresssion (21.5) using the subsample with poverty rates in the interval $59.1984 \pm 13.8$ (as described in the text). Repeat with intervals of $59.1984 \pm 7$ and $59.1984 \pm 20$. Report your estimates of the conditional ATE and standard error. The dependent variable is mort_age59_related_postHS. (The running variable is povrate60.)

**Referenced equations:**

$$
Y=\beta_{0}+\beta_{1} X+\beta_{3}(X-c) D+\theta D+e \tag{21.4}
$$

$$
\widehat{Y}=\underset{(9.13)}{-3.11}+\underset{(0.17)}{0.11} X+\underset{(0.23)}{0.18}(X-59.2) D-\underset{(1.06)}{2.20} D . \tag{21.5}
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Use exact cut-off centering $c = 59.1984$ in $D_{i} = \mathbb{1}\{X_{i} \ge c\}$ and $(X_{i} - c)D_{i}$ (whereas display (21.5) prints rounded $59.2$ and Section 21.8 misprints $59.1984 \pm 13.8$ as $[45.4, 72.0]$ instead of $[45.3984, 72.9984]$), drop observations with missing `mort_age59_related_postHS` or `povrate60`, and specify Eicker–Huber–White heteroskedasticity-robust standard errors.

**Note.** In Section 21.8 the interval $59.1984 \pm 13.8$ is printed as $[45.4, 72.0]$ (an arithmetic slip for $[45.4, 73.0]$). Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 365-365; manuscript p. 758.

---

### Exercise 21.6

**Depends on:** Example (21.2 Head Start application), Definition (21.4 local linear sharp RDD estimator), Definition (21.5 asymptotic variance estimator and standard error for sharp RDD), Example (21.5 Head Start baseline RDD estimate)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.6 Use the datafile LM2007 on the textbook webpage. Replicate the baseline RDD estimate as reported in Table 21.1. This uses a normalized Triangular kernel with a bandwidth of $h=8$. (If you use an unnormalized Triangular kernel (as used, for example, in Stata) this corresponds to a bandwidth of $h=19.6$ ). Repeat with a bandwidth of $h=4$ and $h=12$ (or $h=9.8$ and $h=29.4$ if an unnormalized Triangular kernel is used). Report your estimates of the conditional ATE and standard error.

**Note (addendum).** Mathematical completion (problem hypotheses): Under exact unit-variance rescaling (`Definition (19.3 common normalized second-order kernels)`), normalized Triangular bandwidths $h \in \{4, 8, 12\}$ correspond to $[-1, 1]$ Triangular bandwidths $h_{0} = \sqrt{6}\,h \in \{4\sqrt{6}, 8\sqrt{6}, 12\sqrt{6}\} \approx \{9.798, 19.596, 29.394\}$ (rounded to $\{9.8, 19.6, 29.4\}$), with standard errors defined via one-sided leave-one-out prediction errors $\widetilde{e}_{i}$ in `Definition (21.5 asymptotic variance estimator and standard error for sharp RDD)` after dropping observations with missing outcome or running variable.

**Note.** Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 367-367; manuscript p. 758.

---

### Exercise 21.7

**Depends on:** Example (21.2 Head Start application), Definition (21.4 local linear sharp RDD estimator), Definition (21.5 asymptotic variance estimator and standard error for sharp RDD), Exercise 21.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.7 Use the datafile LM2007 on the textbook webpage. Ludwig and Miller (2007) shows that similar RDD estimates for other forms of mortality do not display similar discontinuities. Perform a similar check. Estimate the conditional ATE using the dependent variable mort_age59_injury_postHS (mortality due to injuries in the 5-9 age group).

**Note (addendum).** Mathematical completion (problem hypotheses): Use the kernel, bandwidth(s), cut-off $c = 59.1984$, and standard-error estimator of `Exercise 21.6`; for this falsification check to test zero placebo jump, assume potential injury-mortality CEFs $m_{0}^{\mathrm{inj}}(x)$ and $m_{1}^{\mathrm{inj}}(x)$ are continuous at $x = c$ with $\mathbb{E}|Y_{d}^{\mathrm{inj}}| < \infty$.

**Note.** Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 369-369; manuscript p. 758.

**Note (references).** (1) Ludwig, Jens, and Douglas L. Miller (2007): “Does head start improve children’s life chances? Evidence from a regression discontinuity design,” *Quarterly Journal of Economics*, 122, 159-208. · [DOI 10.1162/qjec.122.1.159](https://doi.org/10.1162/qjec.122.1.159)

---

### Exercise 21.8

**Depends on:** Exercise 21.7

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.8 Do a similar estimation as in the previous exercise, but using the dependent variable mort_age25plus_related_postHS (mortality due to HS-related causes in the 25+ age group).

**Note.** Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 371-371; manuscript p. 759.

---

### Exercise 21.9

**Depends on:** Exercise 21.7, Exercise 21.8

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.9 Do a similar estimation as in the previous exercise, but using the dependent variable mort_age59_related_preHS (mortality due to HS-related causes in the 5-9 age group during 1959-1964, before the Head Start program was started).

**Note.** Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 373-373; manuscript p. 759.
