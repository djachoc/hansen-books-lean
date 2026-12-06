<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — examples_ch06.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 19 entries (19 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (6.2 sampling letters)

**Depends on:** Definition (6.2 population distribution), Definition 6.2

**Statement.**
*[Figure 6.1: image not reproduced; see manuscript p. 129.]*
Figure 6.1: Sampling and Inference

Figure 6.1 illustrates the process of sampling. On the left is the population of letters "a" through "z". Five are selected at random and become the sample indicated on the right.

The problem of inference is to learn about the underlying process – the population distribution or data generating process – by examining the observations. Figure 6.1 illustrates the problem of inference by the arrow drawn at the bottom of the graph. Inference means that based on the sample (in this case the observations \{b,e,h,m,x\}) we want to infer properties of the originating population.

**Note.** Section 6.2 Samples. Source passage: Ch_06/Ch_06.md, lines 35-40; manuscript p. 129.

---

### Example (Section 6.3 March 2009 CPS)

**Depends on:** Definition 6.2, Definition 6.3

**Statement.**
We illustrate the concept of sampling with a popular economics data set. This is the March 2009 Current Population Survey which has extensive information on the U.S. population. For this illustration we use the sub-sample of married (spouse present) Black female wage earners with 12 years potential work experience. This sub-sample has 20 observations. (This sub-sample was selected mostly to ensure a small sample.)

In Table 6.1 we display the observations. Each row is an individual observation, which are the data for an individual person. The columns correspond to the variables (measurements) for the individuals. The second column is the reported wage (total annual earnings divided by hours worked). The third column is years of education.

There are two basic ways to view the numbers in Table 6.1. First, we could view them as numbers. These are the wages and education levels of these twenty individuals. Taking this view we can learn about the wages/education of these specific people – this specific population – but nothing else. Alternatively, we could view them as the result of a random sample from a large population. Taking this view we can learn about the wages/education of the population. In this viewpoint we are not interested per se in the wages/education of these specific people; rather we are interested in the wages/education of the population and use the information on these twenty individuals as a window to learn about the broader group. This second view is the statistical view.

As we we will learn, it turns out that it is difficult to make inferences about the general population from just twenty observations. Larger samples are needed for reasonable precision. We selected a sample with twenty observations for numerical simplicity and pedagogical value.

We will use this example through the next several chapters to illustrate estimation and inference methods.

Table 6.1: Observations From CPS Data Set
| Observation | Wage | Education |
| :--- | :--- | :--- |
| 1 | 37.93 | 18 |
| 2 | 40.87 | 18 |
| 3 | 14.18 | 13 |
| 4 | 16.83 | 16 |
| 5 | 33.17 | 16 |
| 6 | 29.81 | 18 |
| 7 | 54.62 | 16 |
| 8 | 43.08 | 18 |
| 9 | 14.42 | 12 |
| 10 | 14.90 | 16 |
| 11 | 21.63 | 18 |
| 12 | 11.09 | 16 |
| 13 | 10.00 | 13 |
| 14 | 31.73 | 14 |
| 15 | 11.06 | 12 |
| 16 | 18.75 | 16 |
| 17 | 27.35 | 14 |
| 18 | 24.04 | 16 |
| 19 | 36.06 | 18 |
| 20 | 23.08 | 16 |

**Note.** Section 6.3 Empirical Illustration. Source passage: Ch_06/Ch_06.md, lines 50-58, 64-86; manuscript p. 130-131.

---

### Example (6.5 mean wage and education)

**Depends on:** Example (Section 6.3 March 2009 CPS), Definition 6.7

**Statement.**
To illustrate, consider the random sample presented in Table 6.1. There are two variables listed in the table: wage and education. The population means of these variables are $\mu _ {\text {wage }}$ and $\mu _ {\text {education }}$. The "population" in this case is the conceptually infinitely-large population of married (spouse present) Black female wage earners with 12 years potential work experience in the United States in 2009. There is no obvious reason why this population expectation should be the same for an arbitrary different population, such as wage earners in Norway, Cambodia, or the planet Neptune. But they are likely to be similar to population means for similar populations, such as if we look at the similar sub-group with 15 years work experience (instead of 12 years). It is constructive to understand the population for which the parameter applies, and understand which generalizations are reasonable and which less reasonable.

For this sample the sample means are

$$
    \begin{aligned}
    \bar{X} _ {\text {wage }} & =25.73 \cr
    \bar{X} _ {\text {education }} & =15.7 .
    \end{aligned}
$$

This means that our estimate – based on this information – of the average wage for this population is about &#8203;\$26 dollars per hour, and our estimate of the average education is about 16 years.

**Note.** Section 6.5 Sample Mean. Source passage: Ch_06/Ch_06.md, lines 122-133; manuscript p. 132.

---

### Example (6.6 second raw moment)

**Depends on:** Definition (6.6 analog estimator of a transformed mean)

**Statement.**
For example, the analog estimator of $\mu _ {2}^{\prime}$ is

$$
    \widehat{\mu} _ {2}^{\prime}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{2} .
$$

**Note.** Section 6.6 Expected Value of Transformations. Source passage: Ch_06/Ch_06.md, lines 153-157; manuscript p. 133.

---

### Example (6.6 mean log wage)

**Depends on:** Example (Section 6.3 March 2009 CPS), Definition (6.6 analog estimator of a transformed mean), Theorem 2.12

**Statement.**
As another example, consider the parameter $\theta=\mu _ {\log (X)}=𝔼[\log (X)]$. The analog estimator is

$$
    \widehat{\theta}=\bar{X} _ {\log (X)}=\frac{1}{n} \sum _ {i=1}^{n} \log \left(X _ {i}\right) .
$$

It is very common in economic applications to work with variables in logarithmic scale. This is done for a number of reasons, including that it makes differences proportionate rather than linear. In our example data set the estimate is

$$
    \bar{X} _ {\log (\text { wage })}=3.13 .
$$

It is important to recognize that this is not $\log (\bar{X})$. Indeed Jensen's inequality (Theorem 2.12) shows that $\bar{X} _ {\log \text { (wage) }}\lt\log (\bar{X})$. In this application $3.13\lt3.25 \simeq \log (25.73)$.

**Note (addendum).** Mathematical completion: Well-posedness of $\theta = 𝔼[\log(X)]$ and $\bar{X} _ {\log(X)} = \frac{1}{n}\sum _ {i=1}^{n}\log(X _ {i})$ requires $n \ge 1$, strictly positive support $ℙ(X \gt 0) = 1$ (so $X _ {i} \gt 0$ a.s. for all $i$), and $𝔼\vert\log(X)\vert \lt \infty$. In the comparison with $\log(\bar{X} _ {n})$, Theorem 2.12 (Discrete Jensen's inequality; companion `hansen_2022_econometrics :: Result (Jensen's Inequality B.2)`) applied to the strictly convex function $x \mapsto -\log(x)$ on $(0, \infty)$ with equal weights ${1}/n$ yields the weak inequality $\frac{1}{n}\sum _ {i=1}^{n}\log(X _ {i}) \le \log(\bar{X} _ {n})$ in general; the strict inequality $\bar{X} _ {\log(X)} \lt \log(\bar{X} _ {n})$ holds if and only if $n \ge 2$ and $X _ {1}, \dots, X _ {n}$ are not all equal (if $X _ {1} = \dots = X _ {n} = c \gt 0$, equality holds).

**Note.** Section 6.6 Expected Value of Transformations. Source passage: Ch_06/Ch_06.md, lines 159-171; manuscript p. 133.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (6.7 variance and standard deviation)

**Depends on:** Definition (6.7 functions of population moments)

**Statement.**
For example, the population variance of $X$ is

$$
    \sigma^{2}=𝔼\left[(X-𝔼[X])^{2}\right]=𝔼\left[X^{2}\right]-(𝔼[X])^{2} .
$$

This is a function of $𝔼[X]$ and $𝔼\left[X^{2}\right]$. In this example the function $g$ takes the form $g(x)=\left(x^{2}, x\right)$ and $h$ takes the form $h(a, b)=a-b^{2}$. The population standard deviation is

$$
    \sigma=\sqrt{\sigma^{2}}=\sqrt{𝔼\left[X^{2}\right]-(𝔼[X])^{2}} .
$$

In this case $h(a, b)=\left(a-b^{2}\right)^{1 / 2}$.

**Note (addendum).** Mathematical completion: Existence and finiteness of $\sigma^{2}$ and $\sigma$ require $𝔼[X^{2}] \lt \infty$, which implies $𝔼\vert X\vert \le (𝔼[X^{2}])^{1/2} \lt \infty$ (`Result (2.26 finiteness of lower moments)`; Davidson (1994, Theorem 9.23)). For the standard deviation, $h(a, b) = (a - b^{2})^{1/2}$ is real-valued only on the convex parabolic domain $D = \lbrace(a, b) \in ℝ^{2} : a - b^{2} \ge 0\rbrace$; both the population moment pair $(𝔼[X^{2}], 𝔼[X])$ and every realized sample moment pair $(\frac{1}{n}\sum _ {i=1}^{n}X _ {i}^{2}, \bar{X} _ {n})$ ($n \ge 1$) lie in $D$ because $𝔼[X^{2}] - (𝔼[X])^{2} = 𝔼[(X - 𝔼[X])^{2}] \ge 0$ (Theorem 2.6) and $\frac{1}{n}\sum _ {i=1}^{n}X _ {i}^{2} - \bar{X} _ {n}^{2} = \frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2} \ge 0$.

**Note.** Section 6.7 Functions of Parameters. Source passage: Ch_06/Ch_06.md, lines 183-195; manuscript p. 133.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Example (6.7 geometric mean estimator)

**Depends on:** Definition (6.7 plug-in estimator), Definition (6.7 geometric mean)

**Statement.**
The plug-in estimator of the geometric mean is

$$
    \widehat{\beta}=\exp \left(\frac{1}{n} \sum _ {i=1}^{n} \log \left(X _ {i}\right)\right) .
$$

**Note.** Section 6.7 Functions of Parameters. Source passage: Ch_06/Ch_06.md, lines 225-229; manuscript p. 134.

---

### Example (6.7 sample standard deviations)

**Depends on:** Example (Section 6.3 March 2009 CPS), Definition (6.7 plug-in variance and standard deviation), Example (6.5 mean wage and education)

**Statement.**
To illustrate, the sample standard deviations of the three variables discussed in the previous section are as follows.

$$
    \begin{aligned}
    \widehat{\sigma} _ {\text {wage }} & =12.1 \cr
    \widehat{\sigma} _ {\text {log(wage) }} & =0.490 \cr
    \widehat{\sigma} _ {\text {education }} & =2.00
    \end{aligned}
$$

It is difficult to interpret these numbers without a further statistical understanding, but a rough rule is to examine the ratio of the mean to the standard deviation. In the case of the wage this ratio is 2. This means that the spread of the wage distribution is of similar magnitude to the mean of the distribution. This means that the distribution is spread out – that wage rates are diffuse. In contrast, notice that for education the ratio is about 8. This means that years of education is less spread out relative to the mean. This should not be surprising since most individuals receive at least 12 years of education.

**Note.** Section 6.7 Functions of Parameters. Source passage: Ch_06/Ch_06.md, lines 233-243; manuscript p. 134.

---

### Example (6.7 geometric mean wage)

**Depends on:** Example (6.7 geometric mean estimator), Example (6.6 mean log wage), Example (6.5 mean wage and education)

**Statement.**
As another example, the sample geometric mean of the wage distribution is

$$
    \widehat{\beta}=\exp \left(\bar{X} _ {\text {log (wage) }}\right)=\exp (3.13) \simeq 22.9 .
$$

Note that the geometric mean is less than the arithmetic mean (in this example $\bar{X} _ {\text {wage }}=25.73$ ). This inequality is a consequence of Jensen's inequality. For strongly skewed distributions (such as wages) the geometric mean is often similar to the median of the distribution, and the latter is a better measure of the "typical" value in the distribution than the arithmetic mean. In this 20-observation sample the median is 23.55 which is indeed closer to the geometric mean than the arithmetic mean.

**Note (addendum).** Mathematical completion: For $n \ge 1$ and strictly positive observations $X _ {1}, \dots, X _ {n} \gt 0$, $\widehat{\beta} = \exp(\frac{1}{n}\sum _ {i=1}^{n}\log(X _ {i})) = (\prod _ {i=1}^{n}X _ {i})^{1/n}$; applying Theorem 2.12 to the strictly convex function $\exp$ at $u _ {i} = \log(X _ {i})$ gives $\widehat{\beta} = \exp(\frac{1}{n}\sum _ {i=1}^{n}u _ {i}) \le \frac{1}{n}\sum _ {i=1}^{n}\exp(u _ {i}) = \bar{X} _ {n}$ (the arithmetic-geometric mean inequality; companion `hansen_2022_econometrics :: Result (Geometric Mean Inequality B.4)`), with strict inequality $\widehat{\beta} \lt \bar{X} _ {n}$ if and only if $n \ge 2$ and $X _ {1}, \dots, X _ {n}$ are not all equal (and at the population level under $ℙ(X \gt 0) = 1$, $𝔼\vert X\vert \lt \infty$, and $𝔼\vert\log(X)\vert \lt \infty$, Theorem 2.9 / Bass (2024, Proposition 21.6) gives $\exp(𝔼[\log(X)]) \le 𝔼[X]$ with strict inequality unless $X$ is almost surely constant). Note also that for an even sample size ($n = 20$), the sample median interval (`Definition (11.13 empirical quantile interval)`) is $[X _ {(10)}, X _ {(11)}] = [23.08, 24.04]$, whose midpoint from the rounded entries of Table 6.1 is ${23.56}$ (reflecting ${23.55}$ prior to rounding).

**Note.** Section 6.7 Functions of Parameters. Source passage: Ch_06/Ch_06.md, lines 245-251; manuscript p. 134.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Example (6.9 unbiased weighted averages)

**Depends on:** Definition 6.9, Definition (6.9 population mean and variance)

**Statement.**
The sample mean is not the only unbiased estimator. For example, $X _ {1}$ (the first observation) satisfies $𝔼\left[X _ {1}\right]=\mu$ so it is also unbiased.
In general, any weighted average

$$
    \frac{\sum _ {i=1}^{n} w _ {i} X _ {i}}{\sum _ {i=1}^{n} w _ {i}}
$$

with $w _ {i} \geq 0$ is unbiased for $\mu$.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$, $𝔼\vert X\vert \lt \infty$, deterministic constants $w _ {1}, \dots, w _ {n} \in ℝ$ (not random data-dependent weights), and $\sum _ {i=1}^{n}w _ {i} \ne 0$ so the denominator is nonzero (the stated condition $w _ {i} \ge 0$ alone fails when $w _ {1} = \dots = w _ {n} = 0$, giving ${0}/0$; conversely, signed deterministic weights also yield an unbiased estimator whenever $\sum _ {i=1}^{n}w _ {i} \ne 0$).

**Note.** Section 6.9 Estimation Bias. Source passage: Ch_06/Ch_06.md, lines 307-314; manuscript p. 136.

---

### Example (6.9 bias of a scaled mean)

**Depends on:** Definition 6.7, Theorem 6.1, Definition 6.8

**Statement.**
Some estimators are biased. For example, $c \bar{X} _ {n}$ with $c \neq 1$ has expectation $c \mu \neq \mu$ and is therefore biased if ${\mu \neq 0}$.

**Note.** Section 6.9 Estimation Bias. Source passage: Ch_06/Ch_06.md, lines 316-316; manuscript p. 136.

---

### Example (6.9 zero estimator)

**Depends on:** Definition 6.9

**Statement.**
It is possible for an estimator to be unbiased for a set of distributions while biased for other sets. Consider the estimator $\tilde{\mu}=0$. It is biased when ${\mu \neq 0}$ but is unbiased when $\mu=0$. This may seem like a silly example but it is useful to be clear about the contexts where an estimator is unbiased or biased.

**Note.** Section 6.9 Estimation Bias. Source passage: Ch_06/Ch_06.md, lines 318-318; manuscript p. 136.

---

### Example (6.9 nonnegative mean)

**Depends on:** Theorem 6.1, Result (6.9 bias under nonlinear transformations)

**Statement.**
As an example suppose that we know that $\mu=𝔼[X] \geq 0$. A reasonable estimator for $\mu$ would be

$$
    \begin{aligned}
    \widehat{\mu} & = \begin{cases}\bar{X} _ {n} & \text { if } \bar{X} _ {n} \geq 0 \cr
    0 & \text { otherwise }\end{cases} \cr
    & =h\left(\bar{X} _ {n}\right)
    \end{aligned}
$$

where $h(u)=u \mathbb{1}\lbrace u\gt0\rbrace$. Since $h(u)$ is convex we can deduce that $\widehat{\mu}$ is biased upwards: $𝔼[\widehat{\mu}] \geq \mu$.

This last example shows that "reasonable" and "unbiased" are not necessarily the same thing. While unbiasedness seems like a useful property for an estimator, it is only one of many desirable properties. In many cases it may be okay for an estimator to possess some bias if it has other good compensating properties.

**Note (addendum).** Mathematical completion: Assume $n \ge 1$ and $𝔼\vert X\vert \lt \infty$. Notice $h(u) = u\mathbb{1}\lbrace u \gt 0\rbrace = u\mathbb{1}\lbrace u \ge 0\rbrace = \max(u, 0)$ (the two cutoff conventions agree at $u = 0$), which satisfies $\vert h(\bar{X} _ {n})\vert \le \vert\bar{X} _ {n}\vert \in L^{1}(ℙ)$ and is convex on $ℝ$ as the pointwise maximum of the two affine functions $u \mapsto u$ and $u \mapsto 0$: for all $u, v \in ℝ$ and $\lambda \in [0, 1]$, $\max(\lambda u + (1 - \lambda)v, 0) \le \lambda\max(u, 0) + (1 - \lambda)\max(v, 0)$. Furthermore, writing $\max(u, 0) = u + \max(-u, 0)$ yields the exact finite-sample bias formula $\mathop{\mathrm{bias}}\nolimits[\widehat{\mu}] = 𝔼[\max(-\bar{X} _ {n}, 0)] + (𝔼[\bar{X} _ {n}] - \mu) = 𝔼[(-\bar{X} _ {n})\mathbb{1}\lbrace\bar{X} _ {n} \lt 0\rbrace] \ge 0$, which is strictly positive if and only if $ℙ(\bar{X} _ {n} \lt 0) \gt 0$; meanwhile, whenever ${\mu \ge 0}$ and $𝔼[X^{2}] \lt \infty$, $\vert\max(\bar{X} _ {n}, 0) - \mu\vert \le \vert\bar{X} _ {n} - \mu\vert$ holds pointwise (strictly on $\lbrace\bar{X} _ {n} \lt 0\rbrace$), so $\mathop{\mathrm{mse}}\nolimits[\widehat{\mu}] \lt \mathop{\mathrm{mse}}\nolimits[\bar{X} _ {n}]$ whenever $ℙ(\bar{X} _ {n} \lt 0) \gt 0$.

**Note.** Section 6.9 Estimation Bias. Source passage: Ch_06/Ch_06.md, lines 339-351; manuscript p. 136-137.

---

### Example (6.9 bias of CPS estimators)

**Depends on:** Example (Section 6.3 March 2009 CPS), Theorem 6.1, Definition (6.6 analog estimator of a transformed mean), Definition (6.7 plug-in estimator)

**Statement.**
Let us return to the sample statistics shown in Table 6.1. The samples means of wages, log wages, and education are unbiased estimators for their corresponding population expectations. The other estimators (of variance, standard deviation, and geometric mean) are nonlinear funtions of sample moments, so are not necessarily unbiased estimators of their population counterparts without further study.

**Note.** Section 6.9 Estimation Bias. Source passage: Ch_06/Ch_06.md, lines 353-353; manuscript p. 137.

---

### Example (6.13 corrected sample standard deviations)

**Depends on:** Example (Section 6.3 March 2009 CPS), Definition (6.13 bias-corrected variance estimator)

**Statement.**
To illustrate, the bias-corrected sample standard deviations of the three variables discussed in the previous section are as follows.

$$
    \begin{aligned}
    s _ {\text {wage }} & =12.4 \cr
    s _ {\text {log(wage) }} & =0.503 \cr
    s _ {\text {education }} & =2.05
    \end{aligned}
$$

**Note.** Section 6.13 Estimation of Variance. Source passage: Ch_06/Ch_06.md, lines 516-524; manuscript p. 140.

---

### Example (6.14 mean wage)

**Depends on:** Example (6.5 mean wage and education), Example (6.13 corrected sample standard deviations), Result (6.14 standard error of the sample mean)

**Statement.**
**Example**: Mean Wage. Our estimate is 25.73. The standard deviation $s$ equals 12.4. Given the sample size $n=20$ the standard error is $12.4 / \sqrt{20} \simeq 2.78$.

**Note (addendum).** Mathematical completion: From the $n = 20$ CPS observations in Table 6.1, the unrounded bias-corrected sample standard deviation is $s _ {\mathrm{wage}} = 12.4420$ (`Example (6.13 corrected sample standard deviations)`), which yields $s _ {\mathrm{wage}}/\sqrt{20} = 2.7821 \simeq 2.78$ as printed (whereas dividing the rounded display ${12.4}$ by $\sqrt{20}$ gives ${2.7727 \simeq 2.77}$).

**Note.** Section 6.14 Standard Error. Source passage: Ch_06/Ch_06.md, lines 547-547; manuscript p. 140.

---

### Example (6.14 education)

**Depends on:** Example (6.5 mean wage and education), Example (6.13 corrected sample standard deviations), Result (6.14 standard error of the sample mean)

**Statement.**
**Example**: Education. Our estimate is 15.7. The standard deviation is 2.05. The standard error is $2.05 / \sqrt{20} \simeq$ 0.46.

**Note.** Section 6.14 Standard Error. Source passage: Ch_06/Ch_06.md, lines 549-549; manuscript p. 141.

---

### Example (6.15 wage and education correlation)

**Depends on:** Example (Section 6.3 March 2009 CPS), Definition (6.15 sample covariance and correlation)

**Statement.**
For example

$$
    \begin{aligned}
    & \widehat{\mathop{\mathrm{cov}}\nolimits}(\text { wage }, \text { education })=14.8 \cr
    & \widehat{\mathop{\mathrm{corr}}\nolimits}(\text { wage }, \text { education })=0.58 .
    \end{aligned}
$$

In this small $(n=20)$ sample, wages and education are positive correlated. Furthermore the magnitude of the correlation is quite high.

**Note.** Section 6.15 Multivariate Means. Source passage: Ch_06/Ch_06.md, lines 590-599; manuscript p. 141.

---

### Example (6.16 wage order statistics)

**Depends on:** Definition 6.12, Example (Section 6.3 March 2009 CPS)

**Statement.**
For example, $X _ {(1)}=\min _ {1 \leq i \leq n} X _ {i}$ and $X _ {(n)}=\max _ {1 \leq i \leq n} X _ {i}$. Consider the wage observations in Table 6.1. We observe that $\mathit{wage} _ {(1)}=10.00, \mathit{wage} _ {(2)}=11.06, \mathit{wage} _ {(3)}=11.09, \ldots, \mathit{wage} _ {(19)}=43.08, \mathit{wage} _ {(20)}=$ 54.62.

**Note.** Section 6.16 Order $\text{Statistics}{}^{\ast}$. Source passage: Ch_06/Ch_06.md, lines 605-605; manuscript p. 142.
