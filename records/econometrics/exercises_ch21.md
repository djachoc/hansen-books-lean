<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch21.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 9 entries (9 Exercise); 9 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 21.1

**Depends on:** Definition (21.2 sharp regression discontinuity design), Definition (21.3 cut-off conditional ATE and potential outcome CEFs), Definition (21.4 local linear sharp RDD estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.1 We have described the RDD when treatment occurs for $D=\mathbb{1}\lbrace X \geq c\rbrace$. Suppose instead that treatment occurs for $D=\mathbb{1}\lbrace X \leq c\rbrace$. Describe the differences (if any) involved in estimating the conditional ATE $\bar{\theta}$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $Y _ {0}, Y _ {1} \in L^{1}(ℙ)$, versions $m _ {0}(x) = 𝔼[Y _ {0} \mid X = x]$ and $m _ {1}(x) = 𝔼[Y _ {1} \mid X = x]$ are continuous at $x = c$, $X$ has positive density/support on both $(c - \delta _ {0}, c)$ and $(c, c + \delta _ {0})$ (with $ℙ[X = c] = 0$, or tracking the weak-inequality convention $\lbrace X _ {i} \le c\rbrace$ vs $\lbrace X _ {i} \gt c\rbrace$ at $X _ {i} = c$), and at least two distinct $X _ {i}$ values receive positive kernel weight on each side of $c$.

**Note.** Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 357-357; manuscript p. 758.

---

### Exercise 21.2

**Depends on:** Definition (21.2 sharp regression discontinuity design), Definition (21.3 cut-off conditional ATE and potential outcome CEFs), Theorem 21.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.2 Suppose treatment occurs for $D=\mathbb{1}\left\lbrace c _ {1} \leq X \leq c _ {2}\right\rbrace$ where both $c _ {1}$ and $c _ {2}$ are in the interior of the support of $X$. What treatment effects are identified?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume strict ordering $c _ {1} \lt c _ {2}$ (if $c _ {1} = c _ {2}$ and $ℙ[X = c _ {1}] = 0$, then $D = 0$ a.s. and no treated units exist), $Y _ {0}, Y _ {1} \in L^{1}(ℙ)$, positive local support/density of $X$ on open neighborhoods of both $c _ {1}$ and $c _ {2}$, and continuity of $m _ {0}(x) = 𝔼[Y _ {0} \mid X = x]$ and $m _ {1}(x) = 𝔼[Y _ {1} \mid X = x]$ at both $x = c _ {1}$ and $x = c _ {2}$.

**Note.** Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 359-359; manuscript p. 758.

---

### Exercise 21.3

**Depends on:** Definition (21.2 sharp regression discontinuity design), Definition (21.3 cut-off conditional ATE and potential outcome CEFs)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.3 Show that (21.1) is obtained by taking the conditional expectation as described.

**Referenced equations:**

$$
    m(x)=m _ {0}(x) \mathbb{1}\lbrace x\lt c\rbrace+m _ {1}(x) \mathbb{1}\lbrace x \geq c\rbrace . \qquad (21.1)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $(Y _ {0}, Y _ {1}, X)$ are measurable on $(\Omega, ℱ, ℙ)$ with $𝔼\vert Y _ {0}\vert \lt \infty$ and $𝔼\vert Y _ {1}\vert \lt \infty$ so conditional expectations given $X$ exist in $L^{1}(ℙ)$, and interpret pointwise equality at $X = x$ in (21.1) for $P _ {X}$-a.e. $x$ (or for fixed regular versions $m _ {0}(x), m _ {1}(x){}$).

**Note.** Asks for a verification of equation (21.1) in the proof of Theorem 21.1 from $Y = Y _ {0}\mathbb{1}\lbrace X \lt c\rbrace + Y _ {1}\mathbb{1}\lbrace X \geq c\rbrace$. Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 361-361; manuscript p. 758.

---

### Exercise 21.4

**Depends on:** Definition (21.4 local linear sharp RDD estimator), Definition (21.8 simple rectangular-kernel RDD estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.4 Explain why equation (21.4) estimated on the subsample for which $\vert X-c\vert \leq h$ is identical to a local linear regression with a Rectangular bandwidth.

**Referenced equations:**

$$
    Y=\beta _ {0}+\beta _ {1} X+\beta _ {3}(X-c) D+\theta D+e \qquad (21.4)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Interpret "Rectangular bandwidth" as the unnormalized closed-support Rectangular kernel $K _ {0}(u) = \frac{1}{2}\mathbb{1}\lbrace\vert u\vert \le 1\rbrace$ at bandwidth $h \gt 0$ (matching the weak inequality $\vert X _ {i} - c\vert \le h$, or assume $ℙ[\vert X _ {i} - c\vert = h] = 0$ when comparing with strict $\vert u\vert \lt 1$ or normalized Rectangular bandwidth $h/\sqrt{3}$), assume at least two distinct $X _ {i}$ values lie in $[c - h, c)$ and at least two lie in $[c, c + h]$ so both estimators are uniquely defined, and compare the point estimator $\widehat{\theta}$.

**Note.** Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 363-363; manuscript p. 758.

---

### Exercise 21.5

**Depends on:** Example (21.2 Head Start application), Definition (21.8 simple rectangular-kernel RDD estimator), Example (21.8 Head Start simple RDD regression)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.5 Use the datafile LM2007 on the textbook webpage. Replicate the regresssion (21.5) using the subsample with poverty rates in the interval ${59.1984 \pm 13.8}$ (as described in the text). Repeat with intervals of ${59.1984 \pm 7}$ and ${59.1984 \pm 20}$. Report your estimates of the conditional ATE and standard error. The dependent variable is mort_age59_related_postHS. (The running variable is povrate60.)

**Referenced equations:**

$$
    Y=\beta _ {0}+\beta _ {1} X+\beta _ {3}(X-c) D+\theta D+e \qquad (21.4)
$$

$$
    \widehat{Y}=\underset{(9.13)}{-3.11}+\underset{(0.17)}{0.11} X+\underset{(0.23)}{0.18}(X-59.2) D-\underset{(1.06)}{2.20} D . \qquad (21.5)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Use exact cut-off centering $c = 59.1984$ in $D _ {i} = \mathbb{1}\lbrace X _ {i} \ge c\rbrace$ and $(X _ {i} - c)D _ {i}$ (whereas display (21.5) prints rounded ${59.2}$ and Section 21.8 misprints ${59.1984 \pm 13.8}$ as $[45.4, 72.0]$ instead of $[45.3984, 72.9984]$), drop observations with missing `mort_age59_related_postHS` or `povrate60`, and specify Eicker–Huber–White heteroskedasticity-robust standard errors.

**Note.** In Section 21.8 the interval ${59.1984 \pm 13.8}$ is printed as $[45.4, 72.0]$ (an arithmetic slip for $[45.4, 73.0]$). Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 365-365; manuscript p. 758.

---

### Exercise 21.6

**Depends on:** Example (21.2 Head Start application), Definition (21.4 local linear sharp RDD estimator), Definition (21.5 asymptotic variance estimator and standard error for sharp RDD), Example (21.5 Head Start baseline RDD estimate)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.6 Use the datafile LM2007 on the textbook webpage. Replicate the baseline RDD estimate as reported in Table 21.1. This uses a normalized Triangular kernel with a bandwidth of $h=8$. (If you use an unnormalized Triangular kernel (as used, for example, in Stata) this corresponds to a bandwidth of $h=19.6$ ). Repeat with a bandwidth of $h=4$ and $h=12$ (or $h=9.8$ and $h=29.4$ if an unnormalized Triangular kernel is used). Report your estimates of the conditional ATE and standard error.

**Note (addendum).** Mathematical completion (problem hypotheses): Under exact unit-variance rescaling (`Definition (19.3 common normalized second-order kernels)`), normalized Triangular bandwidths $h \in \lbrace4, 8, 12\rbrace$ correspond to $[-1, 1]$ Triangular bandwidths $h _ {0} = \sqrt{6}\thinspace h \in \lbrace4\sqrt{6}, 8\sqrt{6}, 12\sqrt{6}\rbrace \approx \lbrace9.798, 19.596, 29.394\rbrace$ (rounded to ${\lbrace9.8, 19.6, 29.4\rbrace}$), with standard errors defined via one-sided leave-one-out prediction errors $\widetilde{e} _ {i}$ in `Definition (21.5 asymptotic variance estimator and standard error for sharp RDD)` after dropping observations with missing outcome or running variable.

**Note.** Section 21.12 Exercises. Source passage: Ch_21/Ch_21.md, lines 367-367; manuscript p. 758.

---

### Exercise 21.7

**Depends on:** Example (21.2 Head Start application), Definition (21.4 local linear sharp RDD estimator), Definition (21.5 asymptotic variance estimator and standard error for sharp RDD), Exercise 21.6

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 21.7 Use the datafile LM2007 on the textbook webpage. Ludwig and Miller (2007) shows that similar RDD estimates for other forms of mortality do not display similar discontinuities. Perform a similar check. Estimate the conditional ATE using the dependent variable mort_age59_injury_postHS (mortality due to injuries in the 5-9 age group).

**Note (addendum).** Mathematical completion (problem hypotheses): Use the kernel, bandwidth(s), cut-off $c = 59.1984$, and standard-error estimator of `Exercise 21.6`; for this falsification check to test zero placebo jump, assume potential injury-mortality CEFs $m _ {0}^{\mathrm{inj}}(x)$ and $m _ {1}^{\mathrm{inj}}(x)$ are continuous at $x = c$ with $𝔼\vert Y _ {d}^{\mathrm{inj}}\vert \lt \infty$.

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
