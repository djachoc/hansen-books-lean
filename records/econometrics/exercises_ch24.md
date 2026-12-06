<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch24.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 16 entries (16 Exercise); 16 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 24.1

**Depends on:** Definition 24.1, Definition (24.2 median regression model), Definition (24.2 sign function)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.1** Prove (24.4) in Theorem 24.1.

**Referenced equations:**

$$
    𝔼[\mathop{\mathrm{sgn}}\nolimits(e) \mid X]=0 . \qquad (24.4)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Inherited from `Theorem 24.1`, assume $(Y, X)$ admits a regular conditional distribution $\kappa _ {Y \mid X}(x, \cdot)$ whose conditional CDF $y \mapsto F(y \mid x)$ is continuous at $m(x)$ for $P _ {X}$-a.e. $x$ (so $m(X)$ is Borel measurable, $ℙ[Y \le m(X) \mid X] = 0.5$, and $ℙ[e = 0 \mid X] = 0$ $P _ {X}$-a.s., with (24.4) interpreted $P _ {X}$-almost surely; no moment condition $𝔼\vert Y\vert \lt \infty$ is needed since $\vert\mathop{\mathrm{sgn}}\nolimits(e)\vert \le 1$).

**Note.** Asks for a proof of (24.4) in Theorem 24.1. Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 739-739; manuscript p. 809.

---

### Exercise 24.2

**Depends on:** Definition 24.1

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.2** Prove (24.5) in Theorem 24.1.

**Referenced equations:**

$$
    m(x)=\underset{\theta}{\mathop{\mathrm{argmin}}\nolimits} 𝔼[\vert Y-\theta\vert \mid X=x] . \qquad (24.5)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): For $𝔼[\vert Y - \theta\vert \mid X = x]$ to be finite and $m(x)$ in (24.5) to be the *unique* minimizer (rather than one member of a non-singleton median interval), assume $𝔼[\vert Y\vert \mid X = x] \lt \infty$ (implied for $P _ {X}$-a.e. $x$ by $𝔼\vert Y\vert \lt \infty$) and that $y \mapsto F(y \mid x)$ is continuous and strictly increasing across ${0.5}$, i.e. $F(m(x) - \varepsilon \mid x) \lt 0.5 \lt F(m(x) + \varepsilon \mid x)$ for every ${\varepsilon \gt 0}$.

**Note.** Asks for a proof of (24.5) in Theorem 24.1. Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 741-741; manuscript p. 809.

---

### Exercise 24.3

**Depends on:** Definition (24.4 quantile and quantile operator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.3** Define $\psi(x)=\tau-\mathbb{1}\lbrace x\lt0\rbrace$. Let $\theta$ satisfy $𝔼[\psi(Y-\theta)]=0$. Is $\theta$ a quantile of the distribution of $Y$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\tau \in (0, 1)$ (or $[0, 1]$) and allow $Y$ to have an *arbitrary* (possibly discrete or mixed, non-continuous) probability distribution $F$; evaluate the question both against the chapter's equality $ℙ[Y \le q _ {\tau}] = \tau$ in `Definition (24.4 quantile and quantile operator)` and against the general quantile interval $F(\theta-) \le \tau \le F(\theta)$ / canonical quantile $\inf\lbrace y \in ℝ : F(y) \ge \tau\rbrace$ (`hansen_2022_probabilitystatistics :: Definition 11.2`).

**Note.** Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 743-743; manuscript p. 809.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Exercise 24.4

**Depends on:** Definition 24.1, Definition (24.2 linear median regression model), Definition (24.3 LAD estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.4** Take the model $Y=X^{\prime} \beta+e$ where the distribution of $e$ given $X$ is symmetric about zero.

(a) Find $𝔼[Y \mid X]$ and med $[Y \mid X]$.
(b) Do OLS and LAD estimate the same coefficient $\beta$ or different coefficients?
(c) Under which circumstances would you prefer LAD over OLS? Under which circumstances would you prefer OLS over LAD? Explain.

**Note (addendum).** Mathematical completion (problem hypotheses): Symmetry of $e \mid X$ about ${0}$ ($-e \mid X \stackrel{d}{=} e \mid X$) alone does not guarantee existence of $𝔼[Y \mid X]$ or uniqueness of $\mathop{\mathrm{med}}\nolimits[Y \mid X]$: assume $𝔼[\vert e\vert \mid X] \lt \infty$ $P _ {X}$-a.s. for $𝔼[Y \mid X]$ in part (a) to exist, $F _ {e \mid X}(-\varepsilon \mid X) \lt 0.5 \lt F _ {e \mid X}(\varepsilon \mid X)$ (${\forall \varepsilon \gt 0}$, $P _ {X}$-a.s.) for $\mathop{\mathrm{med}}\nolimits[Y \mid X]$ to be unique, and—for consistent estimation and asymptotic efficiency comparisons in parts (b)–(c)—i.i.d. sampling with $𝔼[XX^{\prime}] \gt 0$, $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$ (when comparing OLS), and bounded continuous $f _ {e \mid X}(\cdot \mid X)$ near ${0}$ with $𝔼[XX^{\prime}f _ {e \mid X}(0 \mid X)] \gt 0$ (`Theorem 24.3` and `Theorem 24.4`).

**Note.** Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 745-749; manuscript p. 810.

---

### Exercise 24.5

**Depends on:** Definition (24.3 LAD estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.5** You are interested in estimating the equation $Y=X^{\prime} \beta+e$. You believe the regressors are exogenous, but you are uncertain about the properties of the error. You estimate the equation both by least absolute deviations (LAD) and OLS. A colleague suggests that you should prefer the OLS estimate, because it produces a higher $R^{2}$ than the LAD estimate. Is your colleague correct?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $X _ {i}$ contains an intercept, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} \gt 0$ so the residual-based $R^{2}(\tilde{\beta}) := 1 - \sum _ {i=1}^{n}(Y _ {i} - X _ {i}^{\prime}\tilde{\beta})^{2}/\sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2}$ is well-defined, and interpret regressor exogeneity so that $\beta$ is well-defined as the target parameter (e.g., $e \perp X$ or $𝔼[e \mid X] = \mathop{\mathrm{med}}\nolimits[e \mid X] = 0$ when $𝔼\vert e\vert \lt \infty$).

**Note.** Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 751-751; manuscript p. 810.

---

### Exercise 24.6

**Depends on:** Definition 24.2, Definition (24.4 quantile regression model), Definition (24.4 check function)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.6** Prove (24.13) in Theorem 24.2.

**Referenced equations:**

$$
    𝔼\left[\psi _ {\tau}(e) \mid X\right]=0 . \qquad (24.13)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Inherited from `Theorem 24.2`, assume $\tau \in (0, 1)$, a regular conditional distribution $\kappa _ {Y \mid X}(x, \cdot)$ with $y \mapsto F(y \mid x)$ continuous at $q _ {\tau}(x)$ for $P _ {X}$-a.e. $x$ (so $q _ {\tau}(X)$ is Borel measurable, $ℙ[Y \le q _ {\tau}(X) \mid X] = \tau$, and $ℙ[e = 0 \mid X] = 0$ $P _ {X}$-a.s., with (24.13) holding $P _ {X}$-almost surely; no moment condition $𝔼\vert Y\vert \lt \infty$ is required).

**Note.** Asks for a proof of (24.13) in Theorem 24.2. Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 753-753; manuscript p. 810.

---

### Exercise 24.7

**Depends on:** Definition 24.2, Definition (24.4 check function)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.7** Prove (24.14) in Theorem 24.2.

**Referenced equations:**

$$
    q _ {\tau}(x)=\underset{\theta}{\mathop{\mathrm{argmin}}\nolimits} 𝔼\left[\rho _ {\tau}(Y-\theta) \mid X=x\right] . \qquad (24.14)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\tau \in (0, 1)$, conditional integrability $𝔼[\vert Y\vert \mid X = x] \lt \infty$ (implied for $P _ {X}$-a.e. $x$ by $𝔼\vert Y\vert \lt \infty$), and—for $q _ {\tau}(x)$ in (24.14) to be the *unique* minimizer rather than an element of a non-singleton quantile interval—that $y \mapsto F(y \mid x)$ is continuous and strictly increasing across $\tau$, i.e. $F(q _ {\tau}(x) - \varepsilon \mid x) \lt \tau \lt F(q _ {\tau}(x) + \varepsilon \mid x)$ for every ${\varepsilon \gt 0}$.

**Note.** Asks for a proof of (24.14) in Theorem 24.2. Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 755-755; manuscript p. 810.

---

### Exercise 24.8

**Depends on:** Definition 24.2, Definition (24.4 quantile regression function)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.8** Suppose $X$ is binary. Show that $ℚ _ {\tau}[Y \mid X]$ is linear in $X$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\tau \in (0, 1)$, $X$ takes values in ${\lbrace0, 1\rbrace}$ (or two distinct real values $\lbrace x _ {0}, x _ {1}\rbrace$ with $x _ {0} \ne x _ {1}$) with non-degenerate support $0 \lt ℙ[X = 1] \lt 1$ so both conditional quantiles $ℚ _ {\tau}[Y \mid X = 0]$ and $ℚ _ {\tau}[Y \mid X = 1]$ are well-defined and finite (using the generalized quantile or assuming continuous conditional CDFs under `Definition 24.2`), and interpret \"linear in $X$\" as affine ($\beta _ {0} + \beta _ {1}X$, i.e. linear in $(1, X)^{\prime}$).

**Note.** Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 757-757; manuscript p. 810.

---

### Exercise 24.9

**Depends on:** Definition 24.2, Definition (24.4 quantile regression function)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.9** Suppose $X _ {1}$ and $X _ {2}$ are binary. Find $ℚ _ {\tau}\left[Y \mid X _ {1}, X _ {2}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\tau \in (0, 1)$, $(X _ {1}, X _ {2}) \in \lbrace0, 1\rbrace^{2}$, and strictly positive joint cell probabilities $ℙ[X _ {1} = d _ {1}, X _ {2} = d _ {2}] \gt 0$ for all four pairs $(d _ {1}, d _ {2}) \in \lbrace0, 1\rbrace^{2}$ (with finite conditional $\tau$-quantiles in every cell, e.g. via the generalized quantile on $\tau \in (0, 1)$ or continuous cell CDFs under `Definition 24.2`).

**Note.** Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 759-759; manuscript p. 810.

---

### Exercise 24.10

**Depends on:** Definition (24.7 quantile regression error density), Theorem 24.3, Definition (24.7 quantile independence)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.10** Show (24.19).

**Referenced equations:**

$$
    𝑸 _ {\tau} \stackrel{\text { def }}{=} 𝔼\left[X X^{\prime} f _ {\tau}(0 \mid X)\right]\gt0 \qquad (24.18)
$$

$$
    𝑸 _ {\tau}=𝔼\left[X X^{\prime}\right] f _ {\tau}(0) . \qquad (24.19)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $𝔼\Vert X\Vert^{2} \lt \infty$ (so $𝔼[XX^{\prime}]$ is finite) and quantile independence $f _ {\tau}(0 \mid X) = f _ {\tau}(0)$ $P _ {X}$-a.s. (correcting the Section 24.7 typo $\text{"}f _ {\tau}(0 \mid x) = f _ {\tau}(e)$\", with $u \mapsto f _ {\tau}(u \mid x)$ bounded and continuous at ${0}$ so $f _ {\tau}(0) = 𝔼[f _ {\tau}(0 \mid X)]$ is uniquely defined; strict positive definiteness $𝑸 _ {\tau} \gt 0$ in (24.18) further requires $𝔼[XX^{\prime}] \gt 0$ and $f _ {\tau}(0) \gt 0$).

**Note.** Asks for a derivation of (24.19) from (24.18) under quantile independence ($f _ {\tau}(0 \mid x)=f _ {\tau}(0){}$). Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 761-761; manuscript p. 810.

---

### Exercise 24.11

**Depends on:** Definition (24.4 linear quantile regression model), Theorem 24.4

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.11** Show under correct specification that $\Omega _ {\tau}=𝔼\left[X X^{\prime} \psi _ {\tau}^{2}\right]$ satisfies the simplification $\Omega _ {\tau}=$ $\tau(1-\tau) 𝑸$.

**Note (addendum).** Mathematical completion (problem hypotheses): In addition to correct conditional quantile specification $ℚ _ {\tau}[Y \mid X] = X^{\prime}\beta _ {\tau}$ ($P _ {X}$-a.s.) for $\tau \in (0, 1)$, assume $𝔼\Vert X\Vert^{2} \lt \infty$ (so $𝑸 = 𝔼[XX^{\prime}]$ is finite) and conditional continuity at zero $ℙ[Y = X^{\prime}\beta _ {\tau} \mid X] = 0$ $P _ {X}$-a.s. (as guaranteed by `Theorem 24.3`'s conditional density $f _ {\tau}(\cdot \mid X)$; if $Y \mid X$ has an atom at $X^{\prime}\beta _ {\tau}$, $ℙ[Y \lt X^{\prime}\beta _ {\tau} \mid X] \ne \tau$ and $\Omega _ {\tau} = \tau(1 - \tau)𝑸$ fails for ${\tau \ne 0.5}$).

**Note.** Here $𝑸=𝔼[X X^{\prime}]$. Asks for a proof of the correct-specification covariance simplification stated in Result (24.7 simplified asymptotic covariance matrices). Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 763-763; manuscript p. 810.

---

### Exercise 24.12

**Depends on:** Definition (24.11 quantile treatment effect and quantile regression derivative), Assumption 24.1, Theorem 24.5

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.12** Take the treatment response setting of Theorem 24.5. Suppose $h\left(0, X _ {2}, U\right)=0$, meaning that the response variable $Y$ is zero whenever there is no treatment. Show that Assumption 24.1.3 is not necessary for Theorem 24.5.

**Note (printed slip).** The statement prints $\text{"}h(0, X _ {2}, U)=0$"; read $\text{"}h(0, X, U)=0$", matching the control vector $X$ in Section 24.11 and Assumption 24.1.

**Note (addendum).** Mathematical completion (problem hypotheses): Read $h(0, X, U) = 0$ for the printed $h(0, X _ {2}, U) = 0$, assume $\tau \in (0, 1)$ and overlap $0 \lt ℙ[D = 1 \mid X = x] \lt 1$, and define conditional quantiles via the generalized inverse $ℚ _ {\tau}[W \mid \cdot] := \inf\lbrace w \in ℝ : ℙ[W \le w \mid \cdot] \ge \tau\rbrace$ (`hansen_2022_probabilitystatistics :: Definition 11.2`) together with left-continuity of $u \mapsto C(x, u)$ in part 2 of `Assumption 24.1`: because $Y = 0$ identically when $D = 0$, the conditional distribution of $Y \mid D = 0, X = x$ is the degenerate point mass $\delta _ {0}$ whose CDF jumps from ${0}$ to ${1}$ at ${0}$, so no solution to `Definition 24.2`'s literal equation $ℙ[Y \le q \mid D = 0, X = x] = \tau$ exists for $\tau \in (0, 1)$, whereas the generalized quantile gives $ℚ _ {\tau}[0 \mid D = 0, X = x] = 0$.

**Note.** Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 765-765; manuscript p. 810.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Exercise 24.13

**Depends on:** Definition (24.4 linear quantile regression model), Definition (24.6 quantile regression estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.13** Using the cps09mar dataset take the sample of Hispanic men with education 11 years or higher. Estimate linear quantile regression functions for log wages on education. Interpret your findings.

**Note.** Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 767-767; manuscript p. 810.

---

### Exercise 24.14

**Depends on:** Definition (24.4 linear quantile regression model), Definition (24.6 quantile regression estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.14** Using the cps09mar dataset take the sample of Hispanic women with education 11 years or higher. Estimate linear quantile regression functions for log wages on education. Interpret.

**Note.** Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 769-769; manuscript p. 810.

---

### Exercise 24.15

**Depends on:** Definition (24.6 quantile regression estimator), Definition (24.9 cluster-robust quantile regression covariance estimator), Example (24.9 school tracking quantile regressions)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.15** Take the Duflo, Dupas, and Kremer (2011) dataset DDK2011 and the subsample of students for which tracking=1. Estimate linear quantile regressions of totalscore on percentile (the latter is the student's test score before the school year). Calculate standard errors by clustered bootstrap. Do the coefficients change meaningfully by quantile? How do you interpret these results?

**Note.** Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 771-771; manuscript p. 810.

**Note (references).** (1) Duflo, Esther, Pascaline Dupas, and Michael Kremer (2011): “Peer effects, teacher incentives, and the impact of tracking: Evidence from a randomized evaluation in Kenya,” *American Economic Review*, 101, 1739-1774. · [DOI 10.1257/aer.101.5.1739](https://doi.org/10.1257/aer.101.5.1739)

---

### Exercise 24.16

**Depends on:** Definition (24.6 quantile regression estimator), Definition (24.13 series quantile regression approximation), Example (24.13 log wage experience profile for college-educated women)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 24.16** Using the cps09mar dataset estimate similarly to Figure 24.6 the quantile regressions for log wages on a $5^{t h}$- order polynomial in experience for college-educated Black women. Repeat for college-educated white women. Interpret your findings.

**Note.** Section 24.17 Exercises. Source passage: Ch_24/Ch_24.md, lines 773-773; manuscript p. 810.
