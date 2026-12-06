<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch10.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 18 entries (18 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (Section 10.2 CPS wage regression)

**Depends on:** Exercise 7.8

**Statement.**
To motivate our discussion we focus on the application presented in Section 3.7, which is a bivariate regression applied to the CPS subsample of married Black female wage earners with 12 years potential work experience and displayed in Table 3.1. The regression equation is

$$
    \log (\mathit{wage})=\beta _ {1} \mathit{education}+\beta _ {2}+e .
$$

The estimates as reported in (4.44) are

$$
    \log (\mathit{wage})=\underset{(0.031)}{0.155} \mathit{education}+\underset{(0.493)}{0.698}+\widehat{e}
$$

$$
    \begin{gathered}
    \widehat{\sigma}^{2}=\underset{(0.043)}{0.144} \cr
    n=20 .
    \end{gathered}
$$

We focus on four estimates constructed from this regression. The first two are the coefficient estimates $\widehat{\beta} _ {1}$ and $\widehat{\beta} _ {2}$. The third is the variance estimate $\widehat{\sigma}^{2}$. The fourth is an estimate of the expected level of wages for an individual with 16 years of education (a college graduate), which turns out to be a nonlinear function of the parameters. Under the simplifying assumption that the error $e$ is independent of the level of education and normally distributed we find that the expected level of wages is

$$
    \begin{aligned}
    \mu & =𝔼[\mathit{wage} \mid \mathit{education}=16] \cr
    & =𝔼\left[\exp \left(16 \beta _ {1}+\beta _ {2}+e\right)\right] \cr
    & =\exp \left(16 \beta _ {1}+\beta _ {2}\right) 𝔼[\exp (e)] \cr
    & =\exp \left(16 \beta _ {1}+\beta _ {2}+\sigma^{2} / 2\right) .
    \end{aligned}
$$

The final equality is $𝔼[\exp (e)]=\exp \left(\sigma^{2} / 2\right)$ which can be obtained from the normal moment generating function. The parameter $\mu$ is a nonlinear function of the coefficients. The natural estimator of $\mu$ replaces the unknowns by the point estimators. Thus

$$
    \widehat{\mu}=\exp \left(16 \widehat{\beta} _ {1}+\widehat{\beta} _ {2}+\widehat{\sigma}^{2} / 2\right)=\underset{(2.29)}{25.80}
$$

The standard error for $\widehat{\mu}$ can be found by extending Exercise 7.8 to find the joint asymptotic distribution of $\widehat{\sigma}^{2}$ and the slope estimates, and then applying the delta method.

We are interested in calculating standard errors and confidence intervals for the four estimates described above.

**Referenced equations:**

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.031)}{0.155} \mathit{education}+\underset{(0.493)}{0.698} . \qquad (4.44)
$$

**Note (addendum).** Mathematical completion: Note two analytical and numerical points in this motivating derivation: (i) the identity $\mu = 𝔼[\mathit{wage} \mid \mathit{education} = 16] = \exp(16\beta _ 1 + \beta _ 2 + \sigma^2/2)$ relies critically on conditional normality and homoskedasticity $e \mid \mathit{education} \sim \mathrm{N}(0, \sigma^2)$ via the Gaussian moment generating function $𝔼[e^{t e} \mid \mathit{education}] = \exp(\frac{1}{2}\sigma^2 t^2)$ at $t = 1$ (if $e$ is non-normal with i.i.d. distribution $F _ e$, $𝔼[e^e] \neq e^{\sigma^2/2}$ and consistent retransformation requires Duan (1983)'s smearing estimator $\exp(16\widehat{\beta} _ 1 + \widehat{\beta} _ 2) \frac{1}{n}\sum _ {i=1}^n \exp(\widehat{e} _ i)$, while heteroskedasticity $\sigma^2(x)$ replaces $\sigma^2$ by $\sigma^2(16){}$); and (ii) evaluating $\exp(16(0.155) + 0.698 + 0.144/2) = \exp(3.25) = 25.7903$, whereas $\widehat{\mu} = 25.80$ uses the unrounded full-sample OLS estimates.

**Note.** Section 10.2 Example. Source passage: Ch_10/Ch_10.md, lines 22-60; manuscript p. 257-258.

**Note (references).** (1) Duan, Naihua (1983): “Smearing estimate: A nonparametric retransformation method,” *Journal of the American Statistical Association*, 78, 605-610. · [DOI 10.1080/01621459.1983.10478017](https://doi.org/10.1080/01621459.1983.10478017)

---

### Example (Section 10.4 jackknife standard errors)

**Depends on:** Example (Section 10.2 CPS wage regression), Definition (10.3 jackknife variance estimator)

**Statement.**
We illustrate by reporting the asymptotic and jackknife standard errors for the four parameter estimates given earlier. In Table 10.1 we report the actual values of the leave-one-out estimates for each of the twenty observations in the sample. The jackknife standard errors are calculated as the scaled square roots of the sample variances of these leave-one-out estimates and are reported in the second-to-last row. For comparison the asymptotic standard errors are reported in the final row.

For all estimates the jackknife and asymptotic standard errors are quite similar. This reinforces the credibility of both standard error estimates. The largest differences arise for $\widehat{\beta} _ {2}$ and $\widehat{\mu}$, whose jackknife standard errors are about 5\% larger than the asymptotic standard errors.

The take-away from our presentation is that the jackknife is a simple and flexible method for variance and standard error calculation. Circumventing technical asymptotic and exact calculations, the jackknife produces estimates which in many cases are similar to asymptotic delta-method counterparts. The jackknife is especially appealing in cases where asymptotic standard errors are not available or are difficult to calculate. They can also be used as a double-check on the reasonableness of asymptotic delta-method calculations.

In Stata, jackknife standard errors for coefficient estimates in many models are obtained by the `vce(jackknife)` option. For nonlinear functions of the coefficients or other estimators the `jackknife` command can be combined with any other command to obtain jackknife standard errors.

To illustrate, below we list the Stata commands which calculate the jackknife standard errors listed above. The first line is least squares estimation with standard errors calculated by the jackknife. The second line calculates the error variance estimate $\widehat{\sigma}^{2}$ with a jackknife standard error. The third line does the same for the estimate $\widehat{\mu}$.

**Stata Commands**

```stata
reg wage education if mbf12 == 1, vce(jackknife)
jackknife (e(rss)/e(N)): reg wage education if mbf12 == 1
jackknife exp(16*_b[education]+_b[_cons]+e(rss)/e(N)/2): ///
    reg wage education if mbf12 == 1
```

Table 10.1: Leave-one-out Estimators and Jackknife Standard Errors
| Observation | $\widehat{\beta} _ {1(-i)}$ | $\widehat{\beta} _ {2(-i)}$ | $\widehat{\sigma} _ {(-i)}^{2}$ | $\widehat{\mu} _ {(-i)}$ |
| :--- | :--- | :--- | :--- | :--- |
| 1 | 0.150 | 0.764 | 0.150 | 25.63 |
| 2 | 0.148 | 0.798 | 0.149 | 25.48 |
| 3 | 0.153 | 0.739 | 0.151 | 25.97 |
| 4 | 0.156 | 0.695 | 0.144 | 26.31 |
| 5 | 0.154 | 0.701 | 0.146 | 25.38 |
| 6 | 0.158 | 0.655 | 0.151 | 26.05 |
| 7 | 0.152 | 0.705 | 0.114 | 24.32 |
| 8 | 0.146 | 0.822 | 0.147 | 25.37 |
| 9 | 0.162 | 0.588 | 0.151 | 25.75 |
| 10 | 0.157 | 0.693 | 0.139 | 26.40 |
| 11 | 0.168 | 0.510 | 0.141 | 26.40 |
| 12 | 0.158 | 0.691 | 0.118 | 26.48 |
| 13 | 0.139 | 0.974 | 0.141 | 26.56 |
| 14 | 0.169 | 0.451 | 0.131 | 26.26 |
| 15 | 0.146 | 0.852 | 0.150 | 24.93 |
| 16 | 0.156 | 0.696 | 0.148 | 26.06 |
| 17 | 0.165 | 0.513 | 0.140 | 25.22 |
| 18 | 0.155 | 0.698 | 0.151 | 25.90 |
| 19 | 0.152 | 0.742 | 0.151 | 25.73 |
| 20 | 0.155 | 0.697 | 0.151 | 25.95 |
| $s^{\text {jack }}$ | 0.032 | 0.514 | 0.046 | 2.39 |
| $s^{\text {asy }}$ | 0.031 | 0.493 | 0.043 | 2.29 |

**Note (addendum).** Mathematical completion: Direct verification from the 20 leave-one-out rows of Table 10.1 via $s^{\mathrm{jack}}(\widehat{\theta}) = \left(\frac{19}{20}\sum _ {i=1}^{20}(\widehat{\theta} _ {(-i)} - \bar{\theta})^2\right)^{1/2}$ gives $s^{\mathrm{jack}}(\widehat{\beta} _ 1) = 0.0316 \simeq 0.032$, $s^{\mathrm{jack}}(\widehat{\beta} _ 2) = 0.5138 \simeq 0.514$, $s^{\mathrm{jack}}(\widehat{\sigma}^2) = 0.0458 \simeq 0.046$, and ${2.43}$ from the rounded 2-decimal $\widehat{\mu} _ {(-i)}$ column (${2.39}$ at machine precision), with the uniform ordering $s^{\mathrm{jack}} \gt s^{\mathrm{asy}}$ reflecting the $(1 - h _ {i i})^{-1}$ leverage inflation in `Result (10.3 jackknife and HC3)` and the Efron–Stein upward variance bias (Efron and Stein (1981, Theorem 2)). Note also that in the illustrative Stata code, the dependent variable `wage` stands for log wage ($\log(\mathit{wage})$ in Section 10.2), and `e(rss)/e(N)` computes the MLE divisor $n^{-1}\sum \widehat{e} _ i^2$ (`n-1` on each leave-one-out sample).

**Note.** Section 10.4 Example. Source passage: Ch_10/Ch_10.md, lines 181-224; manuscript p. 261-262.

**Note (references).** (1) Efron, B. and Stein, C. (1981). "The Jackknife Estimate of Variance." The Annals of Statistics, 9(3), 586-596. · [DOI 10.1214/aos/1176345462](https://doi.org/10.1214/aos/1176345462)

---

### Example (10.6 resampling CPS wage observations)

**Depends on:** Example (Section 10.2 CPS wage regression), Procedure (10.6 nonparametric bootstrap)

**Statement.**
To understand this it is useful to start with the concept of sampling with replacement from the dataset. To continue the empirical example used earlier in the chapter we focus on the dataset displayed in Table 3.1, which has $n=20$ observations. Sampling from this distribution means randomly selecting one row from this table. Mathematically this is the same as randomly selecting an integer from the set ${\lbrace1,2, \ldots, 20\rbrace}$. To illustrate, MATLAB has a random integer generator (the function `randi`). Using the random number seed of 13 (an arbitrary choice) we obtain the random draw 16. This means that we draw observation number 16 from Table 3.1. Examining the table we can see that this is an individual with wage &#8203;\$18.75 and education of 16 years. We repeat by drawing another random integer on the set \{1,2,...,20\} and this time obtain 5. This means we take observation 5 from Table 3.1, which is an individual with wage ${\char"24} 33.17$ and education of 16 years. We continue until we have $n=20$ such draws. This random set of observations are \{16, 5, 17, 20, 20, 10, 13, 16, 13, 15, 1, 6, 2, 18, 8, 14, 6, 7, 1, 8\}. We call this the **bootstrap sample**.

Notice that the observations 1, 6, 8, 13, 16, 20 each appear twice in the bootstrap sample, and the observations 3, 4, 9, 11, 12, 19 do not appear at all. That is okay. In fact, it is necessary for the bootstrap to work. This is because we are **drawing with replacement**. (If we instead made draws without replacement then the constructed dataset would have exactly the same observations as in Table 3.1, only in different order.)

Once again, the bootstrap sample is the constructed dataset with the 20 observations drawn randomly from the original sample. Notationally, we write the $i^{t h}$ bootstrap observation as $\left(Y _ {i}^{\ast}, X _ {i}^{\ast}\right)$ and the bootstrap sample as $\left\lbrace\left(Y _ {1}^{\ast}, X _ {1}^{\ast}\right), \ldots,\left(Y _ {n}^{\ast}, X _ {n}^{\ast}\right)\right\rbrace$. In our present example with $Y$ denoting the log wage the bootstrap sample is

$$
    \left\lbrace\left(Y _ {1}^{\ast}, X _ {1}^{\ast}\right), \ldots,\left(Y _ {n}^{\ast}, X _ {n}^{\ast}\right)\right\rbrace=\lbrace(2.93,16),(3.50,16) \ldots,(3.76,18)\rbrace .
$$

The bootstrap estimate $\widehat{\beta}^{\ast}$ is obtained by applying the least squares estimation formula to the bootstrap sample. Thus we regress $Y^{\ast}$ on $X^{\ast}$. The other bootstrap estimates, in our example $\hat{\sigma}^{2 \ast}$ and $\widehat{\mu}^{\ast}$, are obtained by applying their estimation formulae to the bootstrap sample as well. Writing $\widehat{\theta}^{\ast}= \left(\widehat{\beta} _ {1}^{\ast}, \widehat{\beta} _ {2}^{\ast}, \widehat{\sigma}^{\ast 2}, \widehat{\mu}^{\ast}\right)^{\prime}$ we have the bootstrap estimate of the parameter vector $\theta=\left(\beta _ {1}, \beta _ {2}, \sigma^{2}, \mu\right)^{\prime}$. In our example (the bootstrap sample described above) $\widehat{\theta}^{\ast}=(0.195,0.113,0.107,26.7)^{\prime}$. This is one draw from the bootstrap distribution of the estimates.

To continue our illustration we draw 20 more random integers \{19, 5, 7, 19, 1, 2, 13, 18, 1, 15, 17, 2, 14, 11, 10, 20, 1, 5, 15, 7\} and construct a second bootstrap sample. On this sample we again estimate the parameters and obtain $\widehat{\theta}^{\ast}(2)=(0.175,0.52,0.124,29.3)^{\prime}$. This is a second random draw from the distribution of $\widehat{\theta}^{\ast}$. We repeat this $B$ times, storing the parameter estimates $\widehat{\theta}^{\ast}(b)$. We have thus created a new dataset of bootstrap draws $\left\lbrace\widehat{\theta}^{\ast}(b): b=1, \ldots, B\right\rbrace$. By construction the draws are independent across $b$ and identically distributed.

The number of bootstrap draws, $B$, is often called the "number of bootstrap replications". Typical choices for $B$ are 1000, 5000, and 10,000. We discuss selecting $B$ later, but roughly speaking, larger $B$ results in a more precise estimate at an increased computation cost. For our application we set $B=10{,}000$.

To illustrate, Figure 13.1 displays the densities of the distributions of the bootstrap estimates $\widehat{\beta} _ {1}^{\ast}$ and $\widehat{\mu}^{\ast}$ across 10,000 draws. The dashed lines show the point estimate. You can notice that the density for $\widehat{\beta} _ {1}^{\ast}$ is slightly skewed to the left.

*[Figure 10.1: image not reproduced; see manuscript p. 265.]*

Figure 10.1: Bootstrap Distributions of $\widehat{\beta} _ {1}^{\ast}$ and $\widehat{\mu}^{\ast}$

**Note (printed slip).** The sentence introducing the densities of the bootstrap estimates prints “Figure 13.1”. Read Figure 10.1, the figure that follows it.

**Note (addendum).** Mathematical completion: In the first simulated resample of size $n = 20$, exactly ${14}$ distinct original indices (${14}/20 = 0.70$) appear (`3, 4, 9, 11, 12, 19` omitted), closely matching the exact theoretical expected distinct proportion $1 - (19/20)^{20} \approx 0.6415$ from `Result (10.6 observation inclusion probability)`. Notice why sampling *without* replacement of size $n$ from $\lbrace1, \dots, n\rbrace$ fails completely for any permutation-symmetric estimator $\widehat{\theta} _ n$: every permutation $(Y _ {\pi(1)}, \dots, Y _ {\pi(n)})$ yields $\widehat{\theta}^\ast \equiv \widehat{\theta}$ identically, collapsing the conditional variance to ${0}$.

**Note.** Section 10.6 The Bootstrap Algorithm. Source passage: Ch_10/Ch_10.md, lines 286-288, 300-306, 310-318; manuscript p. 263-265.

---

### Example (10.7 CPS bootstrap standard errors)

**Depends on:** Example (Section 10.2 CPS wage regression), Example (Section 10.4 jackknife standard errors), Definition (10.7 bootstrap standard error)

**Statement.**
In Table 10.2 we report the four parameter estimates introduced in Section 10.2 along with asymptotic, jackknife and bootstrap standard errors. We also report four bootstrap confidence intervals which will be introduced in subsequent sections.

For these four estimators we can see that the bootstrap standard errors are quite similar to the asymptotic and jackknife standard errors. The most noticable difference arises for $\widehat{\beta} _ {2}$, where the bootstrap standard error is about 10\% larger than the asymptotic standard error.

Table 10.2: Comparison of Methods
| &nbsp; | $\widehat{\beta} _ {1}$ | $\widehat{\beta} _ {2}$ | $\widehat{\sigma}^{2}$ | $\widehat{\mu}$ |
| :--- | :--- | :--- | :--- | :--- |
| Estimate | 0.155 | 0.698 | 0.144 | 25.80 |
| Asymptotic s.e. | (0.031) | (0.493) | (0.043) | (2.29) |
| Jackknife s.e. | (0.032) | (0.514) | (0.046) | (2.39) |
| Bootstrap s.e. | (0.034) | (0.548) | (0.041) | (2.38) |
| 95\% Percentile Interval | [0.08, 0.21] | [-0.27, 1.91] | [0.06, 0.22] | [21.4, 30.7] |
| 95\% BC Percentile Interval | [0.08, 0.21] | [-0.25, 1.93] | [0.09, 0.28] | [22.0, 31.5] |
| $95 {\char"25} \mathrm{BC} _ {a}$ Percentile Interval | [0.08, 0.21] | [-0.25, 1.93] | [0.09, 0.28] | [22.0, 31.5] |
| 95\% Percentile-t Interval | [0.09, 0.21] | [-0.20, 1.81] | [0.08, 0.34] | [21.6, 32.2] |

In Stata, bootstrap standard errors for coefficient estimates in many models are obtained by the `vce(bootstrap, reps(#))` option, where `#` is the number of bootstrap replications. For nonlinear functions of the coefficients or other estimators the `bootstrap` command can be combined with any other command to obtain bootstrap standard errors. Synonyms for `bootstrap` are `bstrap` and `bs`.

To illustrate, below we list the Stata commands which will calculate ${ }^{1}$ the bootstrap standard errors listed above.

**Stata Commands**

```stata
reg wage education if mbf12 == 1, vce(bootstrap, reps(10000))
bs (e(rss)/e(N)), reps(10000): reg wage education if mbf12 == 1
bs (exp(16*_b[education]+_b[_cons]+e(rss)/e(N)/2)), reps(10000): ///
    reg wage education if mbf12 == 1
```

${ }^{1}$ They will not *precisely* replicate the standard errors since those in Table 10.2 were produced in Matlab which uses a different random number sequence.

**Note.** The footnote attached to the Stata illustration is in the closing Notes section, working-copy line 1922. Section 10.7 Bootstrap Variance and Standard Errors. Source passage: Ch_10/Ch_10.md, lines 349-376, 1922-1922; manuscript p. 266-267.

---

### Example (10.8 empirical percentile endpoints)

**Depends on:** Definition (10.8 percentile interval), Example (10.6 resampling CPS wage observations)

**Statement.**
For example, if $B=1000, \alpha=0.05$, and the empirical quantile estimator is used, then $C^{\mathrm{pc}}=\left[\widehat{\theta} _ {(25)}^{\ast}, \widehat{\theta} _ {(975)}^{\ast}\right]$.

To illustrate, the 0.025 and 0.975 quantiles of the bootstrap distributions of $\widehat{\beta} _ {1}^{\ast}$ and $\widehat{\mu}^{\ast}$ are indicated in Figure 13.1 by the arrows. The intervals between the arrows are the 95\% percentile intervals.

**Note (printed slip).** The text prints “indicated in Figure 13.1 by the arrows”. Read Figure 10.1, where arrows mark the 0.025 and 0.975 quantiles.

**Note.** Section 10.8 Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 392-394; manuscript p. 267.

---

### Example (10.8 variance and log variance)

**Depends on:** Result (10.8 transformation-respecting percentile interval), Example (10.7 CPS bootstrap standard errors)

**Statement.**
To illustrate the usefulness of the transformation-respecting property consider the variance $\sigma^{2}$. In some cases it is useful to report the variance $\sigma^{2}$ and in other cases it is useful to report the standard deviation $\sigma$. Thus we may be interested in confidence intervals for $\sigma^{2}$ or $\sigma$. To illustrate, the asymptotic 95\% normal confidence interval for $\sigma^{2}$ which we calculate from Table 13.2 is [0.060, 0.228]. Taking square roots we obtain an interval for $\sigma$ of $[0.244,0.477]$. Alternatively, the delta method standard error for $\widehat{\sigma}=0.379$ is 0.057, leading to an asymptotic 95\% confidence interval for $\sigma$ of [0.265, 0.493] which is different. This shows that the delta method is not transformation-respecting. In contrast, the 95\% percentile interval for $\sigma^{2}$ is [0.062, 0.220] and that for $\sigma$ is [0.249, 0.469] which is identical to the square roots of the interval for $\sigma^{2}$.

The bootstrap percentile intervals for the four estimators are reported in Table 13.2.

In Stata, percentile confidence intervals can be obtained by using the command `estat bootstrap, percentile` or the command `estat bootstrap, all` after an estimation command which calculates standard errors via the bootstrap.

**Note (printed slip).** Both references to “Table 13.2” in this passage (the source of the asymptotic interval for $\sigma^{2}$, and the table reporting the percentile intervals) should read Table 10.2.

**Note (addendum).** Mathematical completion: Checking the arithmetic and delta-method curvature: from Table 10.2, $\widehat{\sigma}^2 = 0.144$ with $s^{\mathrm{asy}}(\widehat{\sigma}^2) = 0.043$ gives $[0.144 - 1.96(0.043),\thinspace 0.144 + 1.96(0.043)] = [0.0597, 0.2283] \simeq [0.060, 0.228]$, whose exact square roots are $[\sqrt{0.060}, \sqrt{0.228}] = [0.2449, 0.4775]$; meanwhile for $g(v) = \sqrt{v}$ ($g'(v) = \frac{1}{2\sqrt{v}}$), $\widehat{\sigma} = \sqrt{0.144} = 0.37947$ and the delta-method standard error is $\frac{s^{\mathrm{asy}}(\widehat{\sigma}^2)}{2\widehat{\sigma}} = \frac{0.043}{2(0.37947)} = 0.05666 \simeq 0.057$, giving $[0.379 - 1.96(0.057),\thinspace 0.379 + 1.96(0.057)] = [0.267, 0.491]$ (`[0.265, 0.493]` at machine precision), which shifts upward relative to $[0.245, 0.477]$ by Jensen's concavity gap, whereas for the percentile interval $[\sqrt{0.062}, \sqrt{0.220}] = [0.2490, 0.4690] \simeq [0.249, 0.469]$ holds identically by `Result (10.8 transformation-respecting percentile interval)`.

**Note.** Section 10.8 Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 401-405; manuscript p. 267-268.

---

### Example (10.14 ratio of normal means)

**Depends on:** Theorem 10.10

**Statement.**
Theorem 10.10 showed that the bootstrap estimator of variance is consistent for smooth functions with a bounded $p^{t h}$ order derivative. This is a fairly broad class but excludes many important applications. An example is $\theta=\mu _ {1} / \mu _ {2}$ where $\mu _ {1}=𝔼\left[Y _ {1}\right]$ and $\mu _ {2}=𝔼\left[Y _ {2}\right]$. This function does not have a bounded derivative (unless $\mu _ {2}$ is bounded away from zero) so is not covered by Theorem 10.10.

This is more than a technical issue. When ( $Y _ {1}, Y _ {2}$ ) are jointly normally distributed then it is known that $\widehat{\theta}=\bar{Y} _ {1} / \bar{Y} _ {2}$ does not possess a finite variance. Consequently we cannot expect the bootstrap estimator of variance to perform well. (It is attempting to estimate the variance of $\widehat{\theta}$, which is infinity.)

**Note (addendum).** Mathematical completion: Proof that $\mathop{\mathrm{var}}\nolimits(\bar{Y} _ 1 / \bar{Y} _ 2) = +\infty$ (and indeed $𝔼[\vert\bar{Y} _ 1 / \bar{Y} _ 2\vert] = +\infty$) for i.i.d. bivariate normal $(Y _ {1i}, Y _ {2i})$ whenever $\sigma _ 2^2 = \mathop{\mathrm{var}}\nolimits(Y _ {2i}) \gt 0$ and $Y _ {1i}$ is not a.s. proportional to $Y _ {2i}$ (Fieller (1954); Marsaglia (1965)): decompose $\bar{Y} _ 1 = \alpha _ 0 + \gamma \bar{Y} _ 2 + U$ via Gaussian linear projection where $\gamma = \mathop{\mathrm{cov}}\nolimits(Y _ 1, Y _ 2)/\sigma _ 2^2$, $\alpha _ 0 = \mu _ 1 - \gamma\mu _ 2$, and $U \sim \mathrm{N}(0, \sigma _ {1\vert2}^2 / n)$ is independent of $\bar{Y} _ 2 \sim \mathrm{N}(\mu _ 2, \sigma _ 2^2 / n)$ with $c _ 0 = \alpha _ 0^2 + \sigma _ {1\vert2}^2 / n \gt 0$. Because the Gaussian density $f _ {\bar{Y} _ 2}(y _ 2) = \frac{\sqrt{n}}{\sqrt{2\pi}\sigma _ 2}\exp\negthinspace\left(-\frac{n(y _ 2 - \mu _ 2)^2}{2\sigma _ 2^2}\right)$ is continuous and strictly positive at $y _ 2 = 0$, Tonelli's theorem on $[-\delta, \delta]$ (${\delta \gt 0}$) gives $𝔼[(\bar{Y} _ 1/\bar{Y} _ 2 - \gamma)^2] \ge \int _ {-\delta}^\delta \frac{𝔼[(\alpha _ 0 + U)^2]}{y _ 2^2} f _ {\bar{Y} _ 2}(y _ 2)\thinspace dy _ 2 \ge c _ 0 \negthinspace\left(\inf _ {\vert y _ 2\vert \le \delta} f _ {\bar{Y} _ 2}(y _ 2)\right) \int _ {-\delta}^\delta \frac{1}{y _ 2^2}\thinspace dy _ 2 = +\infty$ (and similarly $𝔼\vert\bar{Y} _ 1/\bar{Y} _ 2 - \gamma\vert \ge 𝔼\vert\alpha _ 0 + U\vert \inf _ {\vert y _ 2\vert\le\delta} f _ {\bar{Y} _ 2}(y _ 2) \int _ {-\delta}^\delta \vert y _ 2\vert^{-1}\thinspace dy _ 2 = +\infty$); likewise in the nonparametric bootstrap, whenever $𝒳 _ n$ contains observations of opposite signs in $Y _ {2i}$, bootstrap draws with $\bar{Y} _ 2^\ast \approx 0$ (or $\bar{Y} _ 2^\ast = 0$ exactly!) occur with positive conditional probability, causing $\widehat{V} _ {\widehat{\theta}}^{\mathrm{boot}}$ to explode across seeds.

**Note.** Section 10.14 Trimmed Estimator of Bootstrap Variance. Source passage: Ch_10/Ch_10.md, lines 703-705; manuscript p. 275-276.

**Note (references).** (1) Fieller, Edgar C. (1954): “Some problems in interval estimation,” *Journal of the Royal Statistical Society: Series B*, 16, 175-185. · [DOI 10.1111/j.2517-6161.1954.tb00159.x](https://doi.org/10.1111/j.2517-6161.1954.tb00159.x) (2) Marsaglia, George (1965): “Ratios of normal variables and ratios of sums of uniform variables,” *Journal of the American Statistical Association*, 60, 193-204. · [DOI 10.1080/01621459.1965.10480783](https://doi.org/10.1080/01621459.1965.10480783)

---

### Example (10.15 peak earnings experience)

**Depends on:** Definition (10.14 trimmed bootstrap variance), Definition (10.3 jackknife variance estimator), Definition (10.7 bootstrap standard error)

**Statement.**
To illustrate the seriousness of the problem we use the simple wage regression (7.31) which we repeat here. This is the subsample of married Black women with 982 observations. The point estimates and standard errors are

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.008)}{0.118} \mathit{education}+\underset{(0.006)}{0.016} \mathit{experience}- \underset{(0.012)}{0.022} \mathit{experience}^{2} / 100+\underset{(0.157)}{0.947} .
$$

We are interested in the experience level which maximizes expected log wages $\theta _ {3}=-50 \beta _ {2} / \beta _ {3}$. The point estimate and standard errors calculated with different methods are reported in Table 10.3 below.

The point estimate of the experience level with maximum earnings is $\widehat{\theta} _ {3}=35$. The asymptotic and jackknife standard errors are about 7. The bootstrap standard error, however, is 825! Confused by this unusual value we rerun the bootstrap and obtain a standard error of 544. Each was computed with 10,000 bootstrap replications. The fact that the two bootstrap standard errors are considerably different when recomputed (with different starting seeds) is indicative of moment failure. When there is an enormous discrepancy like this between the asymptotic and bootstrap standard error, and between bootstrap runs, it is a signal that there may be moment failure and consequently bootstrap standard errors are unreliable.

A trimmed bootstrap with $\tau=25$ (set to slightly exceed three asymptotic standard errors) produces a more reasonable standard error of 10.

One message from this application is that when different methods produce very different standard errors we should be cautious about trusting any single method. The large discrepancies indicate poor asymptotic approximations, rendering all methods inaccurate. Another message is to be cautious about reporting conventional bootstrap standard errors. Trimmed versions are preferred, especially for nonlinear functions of estimated coefficients.

Table 10.3: Experience Level Which Maximizes Expected log Wages
| Estimate | 35.2 |
| :--- | :--- |
| Asymptotic s.e. | (7.0) |
| Jackknife s.e. | (7.0) |
| Bootstrap s.e. (standard) | (825) |
| Bootstrap s.e. (repeat) | (544) |
| Bootstrap s.e. (trimmed) | (10.1) |

**Referenced equations:**

$$
    \widehat{\log (\mathit{wage})}=\underset{(0.008)}{0.118} \mathit{education}+\underset{(0.006)}{0.016} \mathit{experience}- \underset{(0.012)}{0.022} \mathit{experience}^{2} / 100+\underset{(0.157)}{0.947} . \qquad (7.31)
$$

**Note (addendum).** Mathematical completion: Numerically, from the rounded 3-decimal coefficients in (7.31) one obtains $-50(0.016)/(-0.022) = 36.36$ (${35.2}$ in Table 10.3 from unrounded OLS estimates). Notice *why* moment failure strikes $\widehat{\theta} _ 3^\ast = -50 \widehat{\beta} _ 2^\ast / \widehat{\beta} _ 3^\ast$ here even with $n = 982$: the denominator's asymptotic $t$-ratio is only $\widehat{\beta} _ 3 / s(\widehat{\beta} _ 3) = -0.022 / 0.012 = -1.83$, meaning $\widehat{\beta} _ 3^\ast \approx 0$ lies less than ${1.85}$ standard errors from the point estimate! Under `Theorem 10.18`, $ℙ^\ast(\vert\widehat{\beta} _ 3^\ast\vert \lt \epsilon) \approx \Phi(\frac{\epsilon + 0.022}{0.012}) - \Phi(\frac{-\epsilon + 0.022}{0.012}) \approx 2\phi(1.83)\frac{\epsilon}{0.012} \approx 12.5\thinspace\epsilon$, so among $B = 10{,}000$ draws roughly ${12}$ draws satisfy $\vert\widehat{\beta} _ 3^\ast\vert \lt 10^{-4}$, producing $\vert\widehat{\theta} _ 3^\ast\vert \gt 8{,}000$ and dominating the untrimmed sample variance while leaving the trimmed estimator (`Theorem 10.19`) well-behaved (though when the denominator $t$-ratio is as small as $-1.83$, weak-identification Fieller inversion of $ℍ _ 0 : \beta _ 2 + (\theta _ 0 / 50)\beta _ 3 = 0$ is more reliable than any standard-error interval, Fieller (1954)).

**Note.** Section 10.15 Unreliability of Untrimmed Bootstrap Standard Errors. Source passage: Ch_10/Ch_10.md, lines 742-763; manuscript p. 277.

**Note (references).** (1) Fieller, Edgar C. (1954): “Some problems in interval estimation,” *Journal of the Royal Statistical Society: Series B*, 16, 175-185. · [DOI 10.1111/j.2517-6161.1954.tb00159.x](https://doi.org/10.1111/j.2517-6161.1954.tb00159.x)

---

### Example (10.16 log transformation)

**Depends on:** Result (10.16 finite-sample percentile coverage)

**Statement.**
This argument has the following application. Suppose that the parameter of interest is $\theta=\exp (\mu)$ where $\mu=𝔼[Y]$ and suppose $Y$ has a pivotal symmetric distribution about $\mu$. Then even though $\widehat{\theta}= \exp (\bar{Y})$ does not have a symmetric distribution, the percentile interval applied to $\widehat{\theta}$ will have the correct coverage, because the monotonic transformation $\log (\widehat{\theta})$ has a pivotal symmetric distribution.

**Note (addendum).** Mathematical completion: Formally, if $Y _ 1, \dots, Y _ n$ are i.i.d. from a location family $Y _ i = \mu + \varepsilon _ i$ where $\varepsilon _ i$ has a known continuous distribution symmetric around ${0}$, then $\bar{Y} - \mu = \bar{\varepsilon}$ is an exact finite-sample symmetric pivot on $\psi(\theta) = \log \theta \in ℝ$ ($\theta = e^\mu \in (0, \infty){}$), so under the parametric location bootstrap $Y _ i^\ast = \bar{Y} + \varepsilon _ i^\ast$ (`Result (10.16 finite-sample percentile coverage)`) $C^{\mathrm{pc}}$ has exact finite-sample coverage $1 - \alpha$, while under the nonparametric bootstrap $Y _ i^\ast \sim F _ n$ it is invariant to $\exp(\cdot)$ and shares the exact coverage of $C^{\mathrm{pc}}$ for $\mu$.

**Note.** Section 10.16 Consistency of the Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 832-832; manuscript p. 279.

---

### Example (10.17 CPS bias correction)

**Depends on:** Definition (10.17 bias-corrected percentile interval), Example (10.7 CPS bootstrap standard errors)

**Statement.**
The bootstrap BC percentile intervals for the four estimators are reported in Table 13.2. They are generally similar to the percentile intervals, though the intervals for $\sigma^{2}$ and $\mu$ are somewhat shifted to the right.

In Stata, BC percentile confidence intervals can be obtained by using the command `estat bootstrap` after an estimation command which calculates standard errors via the bootstrap.

**Note (printed slip).** The text prints “reported in Table 13.2”. The BC percentile intervals are in Table 10.2.

**Note.** Section 10.17 Bias-Corrected Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 930-932; manuscript p. 281.

---

### Example (10.18 CPS acceleration)

**Depends on:** Definition (10.18 accelerated bias-corrected percentile interval), Example (10.7 CPS bootstrap standard errors)

**Statement.**
The bootstrap $\mathrm{BC} _ {a}$ percentile intervals for the four estimators are reported in Table 13.2. They are generally similar to the BC intervals, though the intervals for $\sigma^{2}$ and $\mu$ are slightly shifted to the right.

In Stata, $\mathrm{BC} _ {a}$ intervals can be obtained by using the command `estat bootstrap, bca` or the command `estat bootstrap, all` after an estimation command which calculates standard errors via the bootstrap using the `bca` option.

**Note (printed slip).** The text prints “reported in Table 13.2”. The $\mathrm{BC} _ {a}$ percentile intervals are in Table 10.2.

**Note (addendum).** Mathematical completion: Computing Efron's jackknife acceleration $\widehat{a} = \frac{\sum _ {i=1}^{20}(\bar{\theta} - \widehat{\theta} _ {(-i)})^3}{6(\sum _ {i=1}^{20}(\bar{\theta} - \widehat{\theta} _ {(-i)})^2)^{3/2}}$ directly from the Table 10.1 leave-one-out columns yields $\widehat{a}(\beta _ 1) \approx -0.002$, $\widehat{a}(\beta _ 2) \approx +0.003$, $\widehat{a}(\sigma^2) \approx +0.063$, and $\widehat{a}(\mu) \approx +0.032$: positive $\widehat{a}$ for $\sigma^2$ and $\mu$ reflects right-skewed sampling distributions whose variance grows with the parameter, shifting both $x(0.025)$ and $x(0.975)$ upward (since $\frac{\partial}{\partial a}\negthinspace\left(\frac{w}{1 - a w}\right) = \frac{w^2}{(1 - a w)^2} \gt 0$ for every $w = z _ \beta + z _ 0 \neq 0$!) and moving the $\mathrm{BC} _ a$ interval rightward relative to BC (visible beyond Table 10.2's two-digit rounding).

**Note.** Section 10.18 $\mathrm{BC} _ {a}$ Percentile Interval. Source passage: Ch_10/Ch_10.md, lines 1015-1017; manuscript p. 283.

---

### Example (10.19 two-step studentization)

**Depends on:** Definition (10.19 percentile-t interval)

**Statement.**
It is typical to calculate percentile-t intervals with t-ratios constructed with conventional asymptotic standard errors. But this is not the only possible implementation. The percentile-t interval can be constructed with any data-dependent measure of scale. For example, if $\widehat{\theta}$ is a two-step estimator for which it is unclear how to construct a correct asymptotic standard error, but we know how to calculate a standard error $s(\widehat{\theta})$ appropriate for the second step alone, then $s(\widehat{\theta})$ can be used for a percentile-t-type interval as described above. It will not possess the higher-order accuracy properties of the following section, but it will satisfy the conditions for first-order validity.

**Note (addendum).** Mathematical completion: Formally, if $\sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} \mathrm{N}(0, V _ {\mathrm{total}})$ and $\sqrt{n}(\widehat{\theta}^\ast - \widehat{\theta}) \xrightarrow{d^\ast} \mathrm{N}(0, V _ {\mathrm{total}})$ while a naive second-step scale $s(\widehat{\theta})$ satisfies $\sqrt{n} s(\widehat{\theta}) \xrightarrow{p} \sigma _ 2 \gt 0$ and $\sqrt{n} s(\widehat{\theta}^\ast) \xrightarrow{p^\ast} \sigma _ 2 \gt 0$ with $\sigma _ 2^2 \neq V _ {\mathrm{total}}$ (Murphy and Topel (1985)), then $T \xrightarrow{d} \mathrm{N}(0, V _ {\mathrm{total}}/\sigma _ 2^2)$ and $T^\ast \xrightarrow{d^\ast} \mathrm{N}(0, V _ {\mathrm{total}}/\sigma _ 2^2)$ share the **same** continuous limit $\xi \sim \mathrm{N}(0, V _ {\mathrm{total}}/\sigma _ 2^2)$, so `Theorem 10.14` guarantees first-order asymptotic coverage $1 - \alpha$; however, because $V _ {\mathrm{total}}/\sigma _ 2^2$ depends on unknown nuisance parameters, $T$ is **not asymptotically pivotal**, so the leading Cornish–Fisher quantile $\sqrt{V _ {\mathrm{total}}/\sigma _ 2^2}\thinspace z _ \alpha$ must be estimated at error $O _ p(n^{-1/2})$ and `Theorem 10.15`'s second-order refinement is lost!

**Note.** Section 10.19 Percentile-t Interval. Source passage: Ch_10/Ch_10.md, lines 1051-1051; manuscript p. 284.

**Note (references).** (1) Murphy, Kevin M. and Robert H. Topel (1985): “Estimation and inference in two-step econometric models,” *Journal of Business and Economic Statistics*, 3, 370-379. · [DOI 10.1080/07350015.1985.10509471](https://doi.org/10.1080/07350015.1985.10509471)

---

### Example (10.19 CPS percentile-t intervals)

**Depends on:** Definition (10.19 percentile-t interval), Example (10.7 CPS bootstrap standard errors)

**Statement.**
The bootstrap percentile-t intervals for the four estimators are reported in Table 13.2. They are similar but somewhat different from the percentile-type intervals, and generally wider. The largest difference arises with the interval for $\sigma^{2}$ which is noticably wider than the other intervals.

**Note (printed slip).** The text prints “reported in Table 13.2”. The percentile-t intervals are in Table 10.2.

**Note.** Section 10.19 Percentile-t Interval. Source passage: Ch_10/Ch_10.md, lines 1101-1101; manuscript p. 285.

---

### Example (10.23 bootstrap F test)

**Depends on:** Procedure (10.23 bootstrap criterion test)

**Statement.**
Special cases of criterion-based tests are minimum distance tests, F tests, and likelihood ratio tests. Take the F test for a linear hypothesis $𝑹^{\prime} \beta=\theta _ {0}$. The $F$ statistic is

$$
    \mathrm{F}=\frac{\left(\widetilde{\sigma}^{2}-\widehat{\sigma}^{2}\right) / q}{\widehat{\sigma}^{2} /(n-k)}
$$

where $\widehat{\sigma}^{2}$ is the unrestricted estimator of the error variance, $\widetilde{\sigma}^{2}$ is the restricted estimator, $q$ is the number of restrictions and $k$ is the number of estimated coefficients. The bootstrap version of the $F$ statistic is

$$
    \mathrm{F}^{\ast}=\frac{\left(\widetilde{\sigma}^{\ast 2}-\widehat{\sigma}^{\ast 2}\right) / q}{\widehat{\sigma}^{\ast 2} /(n-k)}
$$

where $\widehat{\sigma}^{\ast 2}$ is the unrestricted estimator on the bootstrap sample, and $\widetilde{\sigma}^{\ast 2}$ is the restricted estimator which imposes the restriction $\widehat{\theta}=𝑹^{\prime} \widehat{\beta}$.

**Note (printed slip).** The last sentence says that the restricted bootstrap estimator “imposes the restriction $\widehat{\theta}=𝑹^{\prime} \widehat{\beta}$”. That equation defines $\widehat{\theta}$. The restriction imposed on the bootstrap sample is $𝑹^{\prime} \beta=\widehat{\theta}$, with $\widehat{\theta}=𝑹^{\prime} \widehat{\beta}$: the linear case of the constraint $r(\beta)=r(\widehat{\beta})$ used for the bootstrap criterion statistic.

**Note (addendum).** Mathematical completion: Under homoskedastic errors $𝔼[e _ i^2 \mid X _ i] = \sigma^2 \gt 0$ and `Assumption 7.2` with $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$, $q\mathrm{F} \xrightarrow{d} \chi _ q^2$ and $q\mathrm{F}^\ast \xrightarrow{d^\ast} \chi _ q^2$ is asymptotically pivotal (giving an $o(n^{-1})$ size refinement under smooth-function + Cramér conditions), whereas under conditional heteroskedasticity $𝔼[e _ i^2 \mid X _ i] = \sigma^2(X _ i)$, the classical homoskedastic $F$ statistic converges to a non-pivotal weighted chi-squared $\frac{1}{\sigma^2}\sum _ {j=1}^q \lambda _ j \chi _ {1,j}^2 \neq F _ {q, \infty}$, yet under the **pairs bootstrap** (`Procedure (10.23 bootstrap criterion test)`), $q\mathrm{F}^\ast$ converges in $d^\ast$ to the *same* weighted chi-squared law $\frac{1}{\sigma^2}\sum _ {j=1}^q \lambda _ j \chi _ {1,j}^2$ and is therefore **first-order robust to heteroskedasticity** even though $\mathrm{F}$ itself is unstudentized for heteroskedasticity (though a heteroskedasticity-robust Wald statistic `Procedure (10.22 bootstrap Wald test)` is needed to restore asymptotic pivotality and higher-order refinement!).

**Note.** Section 10.23 Criterion-Based Bootstrap Tests. Source passage: Ch_10/Ch_10.md, lines 1322-1334; manuscript p. 290.

---

### Example (10.23 bootstrap likelihood ratio)

**Depends on:** Procedure (10.23 bootstrap criterion test)

**Statement.**
Take the likelihood ratio (LR) test for the hypothesis $r(\beta)=\theta _ {0}$. The LR test statistic is

$$
    \mathrm{LR}=2\left(\ell _ {n}(\widehat{\beta})-\ell _ {n}(\widetilde{\beta})\right)
$$

where $\widehat{\beta}$ is the unrestricted MLE and $\widetilde{\beta}$ is the restricted MLE (imposing $r(\beta)=\theta _ {0}$ ). The bootstrap version is

$$
    \mathrm{LR}^{\ast}=2\left(\ell _ {n}^{\ast}\left(\widehat{\beta}^{\ast}\right)-\ell _ {n}^{\ast}\left(\widetilde{\beta}^{\ast}\right)\right)
$$

where $\ell _ {n}^{\ast}(\beta)$ is the log-likelihood function calculated on the bootstrap sample, $\widehat{\beta}^{\ast}$ is the unrestricted maximizer, and $\widetilde{\beta}^{\ast}$ is the restricted maximizer imposing the restriction $r(\beta)=r(\widehat{\beta})$.

**Note (addendum).** Mathematical completion: Under correct parametric specification with quadratic-mean differentiability and information-matrix equality $𝑰 _ {\beta _ 0} = 𝑱 _ {\beta _ 0} \gt 0$, Wilks' theorem gives $\mathrm{LR} \xrightarrow{d} \chi _ q^2$ and $\mathrm{LR}^\ast \xrightarrow{d^\ast} \chi _ q^2$ (achieving $o(n^{-1})$ Bartlett-type size refinement under Cramér regularity, Hall (1992, Section 4.2)), while under **quasi-maximum likelihood misspecification** ($𝑰 _ {\beta _ 0} \neq 𝑱 _ {\beta _ 0}$, White (1982)), $\mathrm{LR} \xrightarrow{d} \sum _ {j=1}^q \lambda _ j \chi _ {1,j}^2$ is non-pivotal so asymptotic $\chi _ q^2$ critical values fail at first order, yet the **nonparametric pairs bootstrap** $\mathrm{LR}^\ast$ imposing $r(\beta) = r(\widehat{\beta})$ consistently replicates $\sum _ {j=1}^q \lambda _ j \chi _ {1,j}^2$ and restores first-order size $\alpha$!

**Note.** Section 10.23 Criterion-Based Bootstrap Tests. Source passage: Ch_10/Ch_10.md, lines 1336-1348; manuscript p. 290.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) White, Halbert (1982): “Maximum likelihood estimation of misspecified models,” *Econometrica*, 50, 1-25. · [DOI 10.2307/1912526](https://doi.org/10.2307/1912526)

---

### Example (10.25 simulation precision for p-values)

**Depends on:** Definition (10.21 bootstrap p-value), Procedure (10.25 selecting bootstrap replications)

**Statement.**
A useful way to think about the accuracy of bootstrap methods stems from the calculation of p-values. The bootstrap p-value $p^{\ast}$ is an average of $B$ Bernoulli draws. The variance of the simulation estimator of $p^{\ast}$ is $p^{\ast}\left(1-p^{\ast}\right) / B$, which is bounded above by ${1} / 4 B$. To calculate the p-value within, say, 0.01 of the true value with 95\% probability requires a standard error below 0.005. This is ensured if $B \geq 10,000$.

**Note (addendum).** Mathematical completion: Verifying the exact calculation: conditional on $𝒳 _ n$, $\mathop{\mathrm{sd}}\nolimits^\ast(p _ B^\ast) = \sqrt{p _ \infty^\ast(1 - p _ \infty^\ast)/B} \le \frac{1}{2\sqrt{B}}$ (attained at $p _ \infty^\ast = 1/2$), so $\frac{1}{2\sqrt{B}} \le 0.005 \iff \sqrt{B} \ge 100 \iff B \ge 10{,}000$ (giving $1.96 \mathop{\mathrm{sd}}\nolimits^\ast(p _ B^\ast) \le 0.0098 \lt 0.01$ uniformly over all $p _ \infty^\ast \in [0, 1]$, while near the crucial rejection boundary $p _ \infty^\ast = 0.05$, $\mathop{\mathrm{sd}}\nolimits^\ast(p _ B^\ast) = \sqrt{0.05(0.95)/10{,}000} = 0.00218$, so a $95{\char"25}$ simulation margin of error at $p _ \infty^\ast = 0.05$ is only ${\pm 0.0043}$).

**Note.** Section 10.25 How Many Bootstrap Replications? Source passage: Ch_10/Ch_10.md, lines 1387-1387; manuscript p. 292.

---

### Example (10.27 sparse dummy regressor)

**Depends on:** Definition (10.27 pairs bootstrap)

**Statement.**
A technical problem (which is typically ignored) is that it is possible for $𝑿^{\ast \prime} 𝑿^{\ast}$ to be singular in a simulated bootstrap sample, in which case the least squares estimator $\widehat{\beta}^{\ast}$ is not uniquely defined. Indeed, the probability is positive that $𝑿^{\ast \prime} 𝑿^{\ast}$ is singular. For example, the probability that a bootstrap sample consists entirely of one observation repeated $n$ times is $n^{-(n-1)}$. This is a small probability, but positive. A more significant example is sparse dummy variable designs where it is possible to draw an entire sample with only one observed value for the dummy variable. For example, if a sample has $n=20$ observations with a dummy variable with treatment (equals 1) for only three of the 20 observations, the probability is 4\% that a bootstrap sample contains entirely non-treated values (all 0's). 4\% is quite high!

**Note (addendum).** Mathematical completion: Checking both exact combinatorial probabilities: (i) for $n$ draws with replacement from $\lbrace1, \dots, n\rbrace$, there are $n^n$ equally likely ordered index sequences $(I _ 1^\ast, \dots, I _ n^\ast)$, of which $n$ are constant sequences $(j, \dots, j)$ ($j = 1, \dots, n$), giving $ℙ^\ast(I _ 1^\ast = \dots = I _ n^\ast) = \frac{n}{n^n} = n^{-(n-1)}$; and (ii) for a binary dummy $D _ i \in \lbrace0, 1\rbrace$ with $n _ 1 = 3$ ones and $n _ 0 = 17$ zeros among $n = 20$ observations (together with an intercept in $X _ i$), $𝑿^{\ast\prime}𝑿^\ast$ is singular whenever $D _ 1^\ast = \dots = D _ {20}^\ast = 0$ *or* $D _ 1^\ast = \dots = D _ {20}^\ast = 1$, which occurs with exact conditional probability $(17/20)^{20} + (3/20)^{20} = 0.0387595 + 3.325 \times 10^{-17} \approx 3.88{\char"25} \simeq 4{\char"25}$!

**Note.** Section 10.27 Bootstrap Regression. Source passage: Ch_10/Ch_10.md, lines 1440-1440; manuscript p. 293.

---

### Example (10.30 tracking in Kenyan schools)

**Depends on:** Definition (10.30 pairs cluster bootstrap), Definition (10.5 cluster-robust jackknife variance), Definition (10.8 percentile interval), Definition (10.17 bias-corrected percentile interval), Definition (10.18 accelerated bias-corrected percentile interval)

**Statement.**
To illustrate the use of the pairs cluster bootstrap, Table 10.4 reports the estimates of the example from Section 4.21 of the effect of tracking on testscores from Duflo, Dupas, and Kremer (2011). In addition to the asymptotic cluster standard error we report the cluster jackknife and cluster bootstrap standard errors as well as three percentile-type confidence intervals. We use 10,000 bootstrap replications. In this example the asymptotic, jackknife, and cluster bootstrap standard errors are identical, which reflects the good balance of this particular regression design.

Table 10.4: Comparison of Methods for Estimate of Effect of Tracking
| Coefficient on *Tracking* | 0.138 |
| :--- | :--- |
| Asymptotic cluster s.e. | (0.078) |
| Jackknife cluster s.e. | (0.078) |
| Cluster Bootstrap s.e. | (0.078) |
| 95\% Percentile Interval | [-0.013, 0.291] |
| 95\% BC Percentile Interval | [-0.015, 0.289] |
| $95 {\char"25} \mathrm{BC} _ {a}$ Percentile Interval | [-0.018, 0.286] |

In Stata, to obtain cluster bootstrap standard errors and confidence intervals use the options `cluster(id)` `vce(bootstrap, reps(#))`, where `id` is the cluster variable and `#` is the number of replications.

**Note.** Section 10.30 Bootstrap for Clustered Observations. Source passage: Ch_10/Ch_10.md, lines 1616-1628; manuscript p. 298.

**Note (references).** (1) Duflo, Esther, Pascaline Dupas, and Michael Kremer (2011): “Peer effects, teacher incentives, and the impact of tracking: Evidence from a randomized evaluation in Kenya,” *American Economic Review*, 101, 1739-1774. · [DOI 10.1257/aer.101.5.1739](https://doi.org/10.1257/aer.101.5.1739)
