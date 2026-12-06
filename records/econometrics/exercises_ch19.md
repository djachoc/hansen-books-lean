<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — exercises_ch19.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 11 entries (11 Exercise); 11 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Exercise 19.1

**Depends on:** Definition (19.1 nonparametric regression model), Definition (19.8 AMSE and AIMSE), Theorem 19.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 19.1** For kernel regression suppose you rescale $Y$, for example replace $Y$ with ${100} Y$. How should the bandwidth $h$ change? To answer this, first address how the functions $m(x)$ and $\sigma^{2}(x)$ change under rescaling, and then calculate how $\bar{B}$ and $\bar{\sigma}^{2}$ change. Deduce how the optimal $h _ {0}$ changes due to rescaling $Y$. Does your answer make intuitive sense?

**Referenced equations:**

$$
    \mathop{\mathrm{AIMSE}}\nolimits \stackrel{\text { def }}{=} \int _ {S} \mathop{\mathrm{AMSE}}\nolimits(x) f(x) w(x) d x=\int _ {S}\left(h^{4} B(x)^{2}+\frac{R _ {K} \sigma^{2}(x)}{n h f(x)}\right) f(x) w(x) d x=h^{4} \bar{B}+\frac{R _ {K}}{n h} \bar{\sigma}^{2} \qquad (19.5)
$$

$$
    h _ {0}=\left(\frac{R _ {K} \bar{\sigma}^{2}}{4 \bar{B}}\right)^{1 / 5} n^{-1 / 5} . \qquad (19.6)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): For the rescaled regression $Y^{\ast} = c Y$ and the AIMSE-optimal bandwidth $h _ {0}$ in (19.6) to be well-posed before and after rescaling, assume a nonzero scale factor $c \in ℝ \setminus \lbrace0\rbrace$ (at $c = 0$, both $\bar{B}^{\ast}$ and $\bar{\sigma}^{\ast2}$ vanish and (19.6) is ${0}/0$), the interior smoothness and kernel hypotheses of `Theorem 19.1` and `Theorem 19.2`, and measurable $w : S \to [0, \infty)$ such that $0 \lt \bar{B} \lt \infty$, $0 \lt \bar{\sigma}^{2} \lt \infty$, and $0 \lt R _ {K} \lt \infty$.

**Note.** Section 19.27 Exercises. Source passage: Ch_19/Ch_19.md, lines 1209-1209; manuscript p. 704.

---

### Exercise 19.2

**Depends on:** Definition (19.8 AMSE and AIMSE)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 19.2** Show that (19.6) minimizes the AIMSE (19.5).

**Referenced equations:**

$$
    \mathop{\mathrm{AIMSE}}\nolimits \stackrel{\text { def }}{=} \int _ {S} \mathop{\mathrm{AMSE}}\nolimits(x) f(x) w(x) d x=\int _ {S}\left(h^{4} B(x)^{2}+\frac{R _ {K} \sigma^{2}(x)}{n h f(x)}\right) f(x) w(x) d x=h^{4} \bar{B}+\frac{R _ {K}}{n h} \bar{\sigma}^{2} \qquad (19.5)
$$

$$
    h _ {0}=\left(\frac{R _ {K} \bar{\sigma}^{2}}{4 \bar{B}}\right)^{1 / 5} n^{-1 / 5} . \qquad (19.6)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Minimizing (19.5) over the bandwidth domain $h \in (0, \infty)$ requires assuming $n \ge 1$, $0 \lt R _ {K} \lt \infty$, $0 \lt \bar{\sigma}^{2} \lt \infty$, and $0 \lt \bar{B} \lt \infty$ so that (19.6) is finite and strictly positive and defines a unique interior global minimum on $(0, \infty)$.

**Note.** Asks for a proof of Theorem 19.3. Section 19.27 Exercises. Source passage: Ch_19/Ch_19.md, lines 1211-1211; manuscript p. 704.

---

### Exercise 19.3

**Depends on:** Definition (19.4 local linear estimator), Theorem 19.1, Definition (19.6 asymptotic bias and smoothing bias)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 19.3** Describe in words how the bias of the local linear estimator changes over regions of convexity and concavity in $m(x)$. Does this make intuitive sense?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $x$ lies in an interior open region of $\mathop{\mathrm{supp}}\nolimits(X)$ on which the hypotheses of `Theorem 19.1` hold (with $K$ satisfying `Definition 19.1`, and `Definition 19.2` if using the normalized formula $B _ {\mathrm{LL}}(x) = \frac{1}{2}m''(x)$, plus strict convexity $m''(x) \gt 0$ / strict concavity $m''(x) \lt 0$), as at boundary points `Theorem 19.6` multiplies $m''(\underline{x})$ by $\sigma _ {K^{\ast}}^{2} \lt 0$.

**Note.** Section 19.27 Exercises. Source passage: Ch_19/Ch_19.md, lines 1213-1213; manuscript p. 704.

---

### Exercise 19.4

**Depends on:** Definition (19.3 Nadaraya-Watson estimator), Theorem 19.1, Definition (19.6 asymptotic bias and smoothing bias)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 19.4** Suppose the true regression function is linear $m(x)=\alpha+\beta x$ and we estimate the function using the Nadaraya-Watson estimator. Calculate the bias function $B(x)$. Suppose ${\beta\gt0}$. For which regions is $B(x)\gt0$ and for which regions is $B(x)\lt0$ ? Now suppose that ${\beta\lt0}$ and re-answer the question. Can you intuitively explain why the NW estimator is positively and negatively biased for these regions?

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $x$ is an interior point of $\mathop{\mathrm{supp}}\nolimits(X)$ at which `Assumption 19.1` holds, the marginal density $f$ is continuously differentiable in a neighborhood of $x$ with $f(x) \gt 0$, and $K$ is a normalized second-order kernel (`Definition 19.1` and `Definition 19.2`) so `Theorem 19.1` applies.

**Note.** Section 19.27 Exercises. Source passage: Ch_19/Ch_19.md, lines 1215-1215; manuscript p. 704.

---

### Exercise 19.5

**Depends on:** Definition (19.3 Nadaraya-Watson estimator), Theorem 19.1, Definition (19.8 AMSE and AIMSE), Theorem 19.3

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 19.5** Suppose $m(x)=\alpha$ is a constant function. Find the AIMSE-optimal bandwith (19.6) for NW estimation? Explain.

**Referenced equations:**

$$
    h _ {0}=\left(\frac{R _ {K} \bar{\sigma}^{2}}{4 \bar{B}}\right)^{1 / 5} n^{-1 / 5} . \qquad (19.6)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the interior smoothness and kernel conditions of `Theorem 19.1` and `Theorem 19.2` hold on $\mathop{\mathrm{supp}}\nolimits(w)$ with measurable $w \ge 0$, $0 \lt \bar{\sigma}^{2} = \int _ {S}\sigma^{2}(x)w(x)\thinspace dx \lt \infty$, and $0 \lt R _ {K} \lt \infty$, and allow optimization of (19.5) over the extended positive half-line $h \in (0, \infty]$.

**Note.** Section 19.27 Exercises. Source passage: Ch_19/Ch_19.md, lines 1217-1217; manuscript p. 705.

---

### Exercise 19.6

**Depends on:** Proposition 19.1, Definition (19.23 multivariate AIMSE)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 19.6** Prove Theorem 19.11: Show that when $d \geq 1$ the AIMSE optimal bandwidth takes the form $h _ {0}=c n^{-1 /(4+d)}$ and AIMSE is $O\left(n^{-4/(4+d)}\right)$.

**Note (addendum).** Mathematical completion (problem hypotheses): For minimization of the $d$-dimensional isotropic AIMSE in `Definition (19.23 multivariate AIMSE)` over $h \in (0, \infty)$, assume $d \ge 1$, $n \ge 1$, $0 \lt R _ {K} \lt \infty$, $0 \lt \bar{\sigma}^{2} := \int _ {S}\sigma^{2}(x)w(x)\thinspace dx \lt \infty$, and $0 \lt \bar{B} _ {d} := \int _ {S}\bigl(\sum _ {j=1}^{d} B _ {j}(x)\bigr)^{2}f(x)w(x)\thinspace dx \lt \infty$ so that the optimal constant $c \gt 0$ is finite and strictly positive.

**Note.** Asks for a proof of Theorem 19.11. Section 19.27 Exercises. Source passage: Ch_19/Ch_19.md, lines 1219-1219; manuscript p. 705.

---

### Exercise 19.7

**Depends on:** Definition (19.4 local linear estimator), Definition (19.17 pointwise confidence intervals), Definition (19.20 clustered local linear estimator and delete-cluster prediction errors), Definition (19.20 clustered variance estimator and delete-cluster cross-validation), Example (Section 19.21 Application to Testscores)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 19.7** Take the `DDK2011` dataset and the subsample of boys who experienced tracking. As in Section 19.21 use the Local Linear estimator to estimate the regression of *testscores* on *percentile* but now with the subsample of boys. Plot with 95\% confidence intervals. Comment on the similarities and differences with the estimate for the subsample of girls.

**Note.** Section 19.27 Exercises. Source passage: Ch_19/Ch_19.md, lines 1221-1221; manuscript p. 705.

---

### Exercise 19.8

**Depends on:** Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator), Definition (19.16 variance estimators and standard errors for kernel regression), Definition (19.17 pointwise confidence intervals)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 19.8** Take the `cps09mar` dataset and the subsample of individuals with *education*=20 (professional degree or doctorate), with *experience* between 0 and 40 years.

(a) Use Nadaraya-Watson to estimate the regression of log(*wage*) on *experience*, separately for men and women. Plot with 95\% confidence intervals. Comment on how the estimated wage profiles vary with experience. In particular, do you think the evidence suggests that expected wages fall for experience levels above 20 for this education group?
(b) Repeat using the Local Linear estimator. How do the estimates and confidence intervals change?

**Note.** Section 19.27 Exercises. Source passage: Ch_19/Ch_19.md, lines 1223-1226; manuscript p. 705.

---

### Exercise 19.9

**Depends on:** Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator), Definition (19.16 variance estimators and standard errors for kernel regression), Definition (19.17 pointwise confidence intervals)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 19.9** Take the `Invest1993` dataset and the subsample of observations with $Q \leq 5$. (In the dataset $Q$ is the variable *vala*.)

(a) Use Nadaraya-Watson to estimate the regression of $I$ on $Q$. (In the dataset $I$ is the variable *inva*.) Plot with 95\% confidence intervals.
(b) Repeat using the Local Linear estimator.
(c) Is there evidence to suggest that the regression function is nonlinear?

**Note.** Section 19.27 Exercises. Source passage: Ch_19/Ch_19.md, lines 1228-1232; manuscript p. 705.

---

### Exercise 19.10

**Depends on:** Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator), Definition (19.16 variance estimators and standard errors for kernel regression), Definition (19.17 pointwise confidence intervals)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 19.10** The `RR2010` dataset is from Reinhart and Rogoff (2010). It contains observations on annual U.S. GDP growth rates, inflation rates, and the debt/gdp ratio for the long time span 1791-2009. The paper made the strong claim that gdp growth slows as debt/gdp increases and in particular that this relationship is nonlinear with debt negatively affecting growth for debt ratios exceeding 90\%. Their full dataset includes 44 countries. Our extract only includes the United States.

(a) Use Nadaraya-Watson to estimate the regression of gdp growth on the debt ratio. Plot with $95 {\char"25}$ confidence intervals.
(b) Repeat using the Local Linear estimator.
(c) Do you see evidence of nonlinearity and/or a change in the relationship at $90 {\char"25}$ ?
(d) Now estimate a regression of gdp growth on the inflation rate. Comment on what you find.

**Note.** Section 19.27 Exercises. Source passage: Ch_19/Ch_19.md, lines 1234-1239; manuscript p. 705.

**Note (references).** (1) Reinhart, Carmen M. and Kenneth S. Rogoff (2010): “Growth in a time of debt,” *American Economic Review: Papers and Proceedings*, 100, 573-578. · [DOI 10.1257/aer.100.2.573](https://doi.org/10.1257/aer.100.2.573)

---

### Exercise 19.11

**Depends on:** Definition (19.3 Nadaraya-Watson estimator), Definition (19.4 local linear estimator), Definition (19.16 variance estimators and standard errors for kernel regression), Definition (19.17 pointwise confidence intervals)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 19.11** We will consider a nonlinear AR(1) model for gdp growth rates

$$
    \begin{aligned}
    & Y _ {t}=m\left(Y _ {t-1}\right)+e _ {t} \cr
    & Y _ {t}=100\left(\left(\frac{\mathit{GDP} _ {t}}{\mathit{GDP} _ {t-1}}\right)^{4}-1\right)
    \end{aligned}
$$

(a) Create GDP growth rates $Y _ {t}$. Extract the level of real U.S. GDP (*gdpc1*) from `FRED-QD` and make the above transformation to growth rates.
(b) Use Nadaraya-Watson to estimate $m(x)$. Plot with $95 {\char"25}$ confidence intervals.
(c) Repeat using the Local Linear estimator.
(d) Do you see evidence of nonlinearity?

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness of the growth-rate transformation requires $\mathit{GDP} _ {t-1} \gt 0$ for all $t \ge 1$. Furthermore, because $\lbrace(Y _ {t}, Y _ {t-1})\rbrace$ is a dependent autoregression rather than an i.i.d. sample, asymptotic validity of the pointwise Nadaraya–Watson and local linear estimators and the standard-error/confidence-interval formulas (19.18)–(19.20) in parts (b)–(c) requires $\lbrace Y _ {t}\rbrace$ to be strictly stationary and strongly mixing ($\alpha$-mixing) with stationary density $f _ {Y}(x) \gt 0$, together with the martingale-difference error condition $𝔼[e _ {t} \mid Y _ {t-1}, Y _ {t-2}, \dots] = 0$ and $𝔼[e _ {t}^{2} \mid Y _ {t-1}, Y _ {t-2}, \dots] = \sigma^{2}(Y _ {t-1})$ (under which local kernel weighting asymptotically decorrelates lags without requiring HAC terms; Robinson (1983); Fan and Yao (2003)).

**Note.** Section 19.27 Exercises. Source passage: Ch_19/Ch_19.md, lines 1241-1253; manuscript p. 705-706.

**Note (references).** (1) Fan, Jianqing and Qiwei Yao (2003): *Nonlinear Time Series: Nonparametric and Parametric Methods*, Springer-Verlag. · [DOI 10.1007/978-0-387-69395-8](https://doi.org/10.1007/978-0-387-69395-8) (2) Robinson, Peter M. (1983): “Nonparametric estimators for time series,” *Journal of Time Series Analysis*, 4, 185-207. · [DOI 10.1111/j.1467-9892.1983.tb00368.x](https://doi.org/10.1111/j.1467-9892.1983.tb00368.x)
