[Econometrics: records](../README.md) / [`examples_ch09`](../examples_ch09.md) / part 1 of 2

### Example (9.1 union wage hypothesis)

**Depends on:** Definition 9.1, Example (Section 4.19 Empirical Example)

**Statement.**
To be specific, take our example of wage determination and consider the question: Does union membership affect wages? We can turn this into a hypothesis test by specifying the null as the restriction that a coefficient on union membership is zero in a wage regression. Consider, for example, the estimates reported in Table 4.1. The coefficient for "Male Union Member" is 0.095 (a wage premium of 9.5\%) and the coefficient for "Female Union Member" is 0.022 (a wage premium of $2.2 {\char"25}$ ). These are estimates, not the true values. The question is: Are the true coefficients zero? To answer this question the testing method asks the question: Are the observed estimates compatible with the hypothesis, in the sense that the deviation from the hypothesis can be reasonably explained by stochastic variation? Or are the observed estimates incompatible with the hypothesis, in the sense that that the observed estimates would be highly unlikely if the hypothesis were true?

**Note (printed slip).** The text cites Table 4.1 for these estimates; the wage regression is Table 4.2 (Section 4.19), which gives 0.023 for “Female Union Member” (the value used in Section 9.6), not the 0.022 printed here.

**Note (addendum).** Mathematical completion: In a semi-logarithmic CEF $𝔼[\log(\mathit{wage}) \mid X] = X^{\prime}\beta$ with conditional error distribution invariant to the binary union indicator, the exact proportional wage premium is $\exp(\beta _ {j}) - 1$ (`Result (2.4 percentage differences and logarithms)`, giving $\exp(0.095) - 1 \approx 9.97{\char"25}$ for men and $\exp(0.023) - 1 \approx 2.33{\char"25}$ for women in Table 4.2 of `Example (Section 4.19 Empirical Example)`), and strict monotonicity of $\beta _ {j} \mapsto \exp(\beta _ {j}) - 1$ ensures $\exp(\beta _ {j}) - 1 = 0 \iff \beta _ {j} = 0$.

**Note.** Section 9.1 Hypotheses. Source passage: Ch_09/Ch_09.md, lines 44-44; manuscript p. 222.

---

### Example (9.3 normal critical value)

**Depends on:** Definition (9.3 significance level and asymptotic critical value), Definition (9.2 absolute t-statistic)

**Statement.**
For example, since $2(1-\Phi(1.96))=0.05$ it follows that the 5\% asymptotic critical value for the absolute t-statistic is $c=1.96$. Calculation of normal critical values is done numerically in statistical software. For example, in MATLAB the command is `norminv(1-α/2)`.

**Note (addendum).** Mathematical completion: Solving $2(1 - \Phi(c)) = 0.05 \iff \Phi(c) = 0.975$ via the strictly increasing bijection $\Phi : ℝ \to (0, 1)$ gives the exact critical value $c = \Phi^{-1}(0.975) \approx 1.95996398$, whereas at the rounded ${1.96}$ we have $2(1 - \Phi(1.96)) \approx 0.04999579 \simeq 0.05$.

**Note.** Section 9.3 Type I Error. Source passage: Ch_09/Ch_09.md, lines 112-112; manuscript p. 224.

---

### Example (9.5 randomized test with trivial power)

**Depends on:** Definition (9.3 Type I error and size), Definition (9.5 Type II error and power)

**Statement.**
It is important to consider the power of a test when interpreting hypothesis tests as an overly narrow focus on size can lead to poor decisions. For example, it is easy to design a test which has perfect size yet has trivial power. Specifically, for any hypothesis we can use the following test: Generate a random variable $U \sim U[0,1]$ and reject $ℍ _ {0}$ if $U\lt\alpha$. This test has exact size of $\alpha$. Yet the test also has power precisely equal to $\alpha$. When the power of a test equals the size we say that the test has **trivial power**. Nothing is learned from such a test.

**Note (addendum).** Mathematical completion: Formally, adjoining an auxiliary uniform variable $U \sim \mathrm{U}[0, 1]$ independent of the sample $(Y _ {1}, X _ {1}), \dots, (Y _ {n}, X _ {n})$ on the product space $(𝒳 _ {n} \times [0, 1],\thinspace P^{\otimes n} \otimes \mathrm{Leb})$ defines the randomized test $\phi(\text{data}, U) = \mathbb{1}\lbrace U \lt \alpha\rbrace$, which satisfies $(P^{\otimes n} \otimes \mathrm{Leb})(U \lt \alpha) = \mathrm{Leb}([0, \alpha)) = \alpha$ for *every* $P \in 𝒫$; thus its uniform finite-sample size is $\sup _ {P \in 𝒫 _ {0}}\pi(P) = \alpha$ and its power is identically $\pi(P) = \alpha$ across $𝒫 _ {1}$ (forming the constant lower benchmark defining unbiased tests $\pi(P) \ge \alpha$).

**Note.** Section 9.5 Type II Error and Power. Source passage: Ch_09/Ch_09.md, lines 153-153; manuscript p. 225.

---

### Example (9.6 union wage significance)

**Depends on:** Example (9.1 union wage hypothesis), Definition (9.6 statistical significance), Definition (9.2 absolute t-statistic), Definition (9.5 Type II error and power), Example (Section 4.19 Empirical Example)

**Statement.**
Let us return to the example about the union wage premium as measured in Table 4.1. The absolute t-statistic for the coefficient on "Male Union Member" is ${0.095} / 0.020=4.7$, which is greater than the $5 {\char"25}$ asymptotic critical value of 1.96. Therefore we reject the hypothesis that union membership does not affect wages for men. In this case we can say that union membership is statistically significant for men. However, the absolute t-statistic for the coefficient on "Female Union Member" is ${0.023} / 0.020=1.2$, which is less than 1.96 and therefore we do not reject the hypothesis that union membership does not affect wages for women. In this case we find that membership for women is not statistically significant.

When a test accepts a null hypothesis (when a test is not statistically significant) a common misinterpretation is that this is evidence that the null hypothesis is true. This is incorrect. Failure to reject is by itself not evidence. Without an analysis of power we do not know the likelihood of making a Type II error and thus are uncertain. In our wage example it would be a mistake to write that "the regression finds that female union membership has no effect on wages". This is an incorrect and most unfortunate interpretation. The test has failed to reject the hypothesis that the coefficient is zero but that does not mean that the coefficient is actually zero.

**Note (printed slip).** The text cites Table 4.1; the union coefficients and standard errors are in Table 4.2 (Section 4.19). Section 9.1 quotes the “Female Union Member” coefficient as 0.022, but Table 4.2 gives the 0.023 used here.

**Note (addendum).** Mathematical completion: At the Table 4.2 figures (`Example (Section 4.19 Empirical Example)`), $0.095/0.020 = 4.75 \gt 1.96$ ($p = 2(1 - \Phi(4.75)) \approx 2.03 \times 10^{-6}$) and $0.023/0.020 = 1.15 \lt 1.96$ ($p = 2(1 - \Phi(1.15)) \approx 0.2501$). Crucially, the $95{\char"25}$ confidence interval for the female union coefficient is $0.023 \pm 1.96(0.020) = [-0.0162, 0.0622]$, which includes positive wage effects exceeding $6{\char"25}$, and by `Theorem 9.10` a true premium of $\theta = 0.020$ (${\delta \approx 1}$) has two-sided $5{\char"25}$ asymptotic power $\Phi(1 - 1.96) + \Phi(-1 - 1.96) \approx 0.170$, i.e. an $83{\char"25}$ Type II error probability of failing to reject $\theta = 0$.

**Note.** Section 9.6 Statistical Significance. Source passage: Ch_09/Ch_09.md, lines 165-167; manuscript p. 226.

---

### Example (9.6 economic significance of wages)

**Depends on:** Definition (9.6 statistical significance)

**Statement.**
In our wage regression example we might consider wage effects of 1\% magnitude or less as being "close to zero". In a log wage regression this corresponds to a dummy variable with a coefficient less than 0.01. If the standard error is sufficiently small (less than 0.005) then a coefficient estimate of 0.01 will be statistically significant but not economically significant. This occurs frequently in applications with very large sample sizes where standard errors can be quite small.

The solution is to focus whenever possible on confidence intervals and the economic meaning of the coefficients. For example, if the coefficient estimate is 0.005 with a standard error of 0.002 then a 95\% confidence interval would be [0.001, 0.009] indicating that the true effect is likely between 0\% and 1\%, and hence is slightly positive but small. This is much more informative than the misleading statement "the effect is statistically positive".

**Note (addendum).** Mathematical completion: Numerically, when $\widehat{\theta} = 0.01$ and $s(\widehat{\theta}) \lt 0.005$, $\vert T(0)\vert = 0.01/s(\widehat{\theta}) \gt 2 \gt \Phi^{-1}(0.975) \approx 1.960$; for $\widehat{\theta} = 0.005$ and $s(\widehat{\theta}) = 0.002$, $\vert T(0)\vert = 2.5 \gt 1.96$ ($p \approx 0.0124$) while $\widehat{\theta} \pm 1.96\thinspace s(\widehat{\theta}) = [0.00108, 0.00892] \simeq [0.001, 0.009] \subset (0, 0.01)$, certifying both ${\theta \gt 0}$ and practical smallness ${\vert\theta\vert \lt 0.01}$ (whereas formally testing substantive negligibility against $\vert\theta\vert \lt \Delta$ at level $\alpha$ via Schuirmann's (1987) two one-sided tests rejects $\vert\theta\vert \ge \Delta$ iff $[\widehat{\theta} - \Phi^{-1}(1 - \alpha)s(\widehat{\theta}),\thinspace \widehat{\theta} + \Phi^{-1}(1 - \alpha)s(\widehat{\theta})] \subset (-\Delta, \Delta){}$).

**Note.** Section 9.6 Statistical Significance. Source passage: Ch_09/Ch_09.md, lines 172-174; manuscript p. 226-227.

**Note (references).** (1) Schuirmann, Donald J. (1987): “A comparison of the two one-sided tests procedure and the power approach for assessing the equivalence of average bioavailability,” *Journal of Pharmacokinetics and Biopharmaceutics*, 15, 657-680. · [DOI 10.1007/BF01068419](https://doi.org/10.1007/BF01068419)

---

### Example (9.7 marriage wage t-statistics)

**Depends on:** Definition (9.2 absolute t-statistic), Definition (9.3 significance level and asymptotic critical value), Example (Section 4.19 Empirical Example)

**Statement.**
Continuing with the wage regression estimates reported in Table 4.1, consider another question: Does marriage status affect wages? To test the hypothesis that marriage status has no effect on wages, we examine the t-statistics for the coefficients on "Married Male" and "Married Female" in Table 4.1, which are ${0.211} / 0.010=22$ and ${0.016} / 0.010=1.7$, respectively. The first exceeds the asymptotic 5\% critical value of 1.96 so we reject the hypothesis for men. The second is smaller than 1.96 so we fail to reject the hypothesis for women. Taking a second look at the statistics we see that the statistic for men (22) is exceptionally high and that for women (1.7) is only slightly below the critical value. Suppose that the t-statistic for women were slightly increased to 2.0 . This is larger than the critical value so would lead to the decision "Reject $ℍ _ {0}$ " rather than "Accept $ℍ _ {0}$ ". Should we really be making a different decision if the t-statistic is 2.0 rather than 1.7? The difference in values is small, shouldn't the difference in the decision be also small? Thinking through these examples it seems unsatisfactory to simply report "Accept $ℍ _ {0}$ " or "Reject $ℍ _ {0}$ ". These two decisions do not summarize the evidence. Instead, the magnitude of the statistic $T$ suggests a "degree of evidence" against $ℍ _ {0}$. How can we take this into account?

**Note (printed slip).** At the printed precision the quotients are 0.211/0.010 = 21.1 and 0.016/0.010 = 1.6, not 22 and 1.7. The reported t-statistics evidently use unrounded estimates: the p-value 0.094 given later in the section for “Married Female” corresponds to a t-statistic of about 1.67.

**Note (printed slip).** The text cites Table 4.1 for the marriage coefficients; they are in Table 4.2 (Section 4.19).

**Note (addendum).** Mathematical completion: Mathematically, the binary decision map $t \mapsto \mathbb{1}\lbrace\vert t\vert \gt c\rbrace$ is discontinuous at $\vert t\vert = c = \Phi^{-1}(0.975) \approx 1.960$, whereas the asymptotic p-value $t \mapsto 2(1 - \Phi(\vert t\vert))$ is smooth ($C^{\infty}$ on $ℝ \setminus \lbrace0\rbrace$) and strictly decreasing in $\vert t\vert$; inverting $p = 0.094 = 2(1 - \Phi(\vert T\vert))$ from `Example (9.7 marriage wage p-values)` recovers the unrounded t-statistic $\vert T\vert = \Phi^{-1}(1 - 0.047) \approx 1.6747 \simeq 1.7$.

**Note.** Section 9.7 P-Values. Source passage: Ch_09/Ch_09.md, lines 178-178; manuscript p. 227.

---

### Example (9.7 marriage wage p-values)

**Depends on:** Example (9.7 marriage wage t-statistics), Definition (9.7 asymptotic p-value)

**Statement.**
Returning to our empirical example, for the test that the coefficient on "Married Male" is zero the p-value is 0.000. This means that it would be nearly impossible to observe a t-statistic as large as 22 when the true value of the coefficient is zero. When presented with such evidence we can say that we "strongly reject" the null hypothesis, that the test is "highly significant", or that "the test rejects at any conventional critical value". In contrast, the p-value for the coefficient on "Married Female" is 0.094. In this context it is typical to say that the test is "close to significant", meaning that the p-value is larger than 0.05, but not too much larger.

**Note (addendum).** Mathematical completion: For $\vert T\vert = 22$, the Gaussian Mills-ratio upper bound $2(1 - \Phi(t)) \le \sqrt{2/\pi}\thinspace t^{-1}e^{-t^{2}/2}$ (`Result (Gaussian Tail Inequality (Chernoff Bound) B.39)`, `hansen_2022_probabilitystatistics :: Exercise 5.10`) yields $p = 2(1 - \Phi(22)) \approx 2.95 \times 10^{-107}$ (and even at the rounded quotient ${21.1}$, $2(1 - \Phi(21.1)) \approx 8.0 \times 10^{-99}$), justifying $p = 0.000$ to three decimal places, while $2(1 - \Phi(1.6747)) = 0.0940$.

**Note.** Section 9.7 P-Values. Source passage: Ch_09/Ch_09.md, lines 210-210; manuscript p. 228.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (9.8 marriage wage intervals)

**Depends on:** Example (9.7 marriage wage p-values)

**Statement.**
For example, consider the question about the effect of marriage status on mean log wages. We had found that the effect is "highly significant" for men and "close to significant" for women. Now, let's construct asymptotic 95\% confidence intervals for the coefficients. The one for men is [0.19, 0.23] and that for women is [-0.00, 0.03]. This shows that average wages for married men are about 19-23\% higher than for unmarried men, which is substantial, while the difference for women is about 0-3\%, which is small. These *magnitudes* are more informative than the results of the hypothesis tests.

**Note (addendum).** Mathematical completion: From Table 4.2 (`Example (Section 4.19 Empirical Example)`: $\widehat{\beta} _ {\mathrm{MM}} = 0.211, s = 0.010$; $\widehat{\beta} _ {\mathrm{MF}} = 0.016, s = 0.010$), (7.35) gives $0.211 \pm 1.96(0.010) = [0.1914, 0.2306] \simeq [0.19, 0.23]$ (corresponding to exact percentage wage differentials $e^{\beta} - 1 \in [21.1{\char"25}, 25.9{\char"25}]$ by `Result (2.4 percentage differences and logarithms)`) and $0.016 \pm 1.96(0.010) = [-0.0036, 0.0356] \simeq [-0.00, 0.03]$ (which contains ${0}$, matching $p = 0.094 \ge 0.05$ by `Definition (9.19 test statistic inversion)`).

**Note.** Section 9.8 t-ratios and the Abuse of Testing. Source passage: Ch_09/Ch_09.md, lines 243-243; manuscript p. 229.

---

### Example (9.9 eight-restriction p-value)

**Depends on:** Theorem 9.2, Definition (9.7 asymptotic p-value)

**Statement.**
The asymptotic p-value for $W$ is $p=1-G _ {q}(W)$, and this is particularly useful when testing multiple restrictions. For example, if you write that a Wald test on eight restrictions $(q=8)$ has the value $W=11.2$ it is difficult for a reader to assess the magnitude of this statistic unless they have quick access to a statistical table or software. Instead, if you write that the p-value is $p=0.19$ (as is the case for $W=11.2$ and $q=8$ ) then it is simple for a reader to interpret its magnitude as "insignificant". To calculate the asymptotic p-value for a Wald statistic in MATLAB use the command `1-chi2cdf(w,q)`.

**Note (addendum).** Mathematical completion: Because $\chi _ {8}^{2} \sim \mathop{\mathrm{Gamma}}\nolimits(4, 1/2)$ has integer shape $q/2 = 4$ (`hansen_2022_probabilitystatistics :: Result (3.17 gamma special cases and rescaling)`), integration by parts gives the exact closed-form survival function $1 - G _ {8}(w) = e^{-w/2}\sum _ {m=0}^{3}\frac{(w/2)^{m}}{m!}$ for $w \ge 0$; evaluating at $w = 11.2$ ($w/2 = 5.6$) yields $p = e^{-5.6}(1 + 5.6 + \frac{5.6^{2}}{2} + \frac{5.6^{3}}{6}) = e^{-5.6}(51.562\overline{6}) \approx 0.19046 \simeq 0.19$ (well below the $5{\char"25}$ critical value $G _ {8}^{-1}(0.95) \approx 15.5073$).

**Note.** Section 9.9 Wald Tests. Source passage: Ch_09/Ch_09.md, lines 279-279; manuscript p. 230.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (9.9 union wage restrictions)

**Depends on:** Definition (9.9 Wald statistic), Definition (9.9 F version of Wald statistic), Theorem 9.2, Example (Section 4.19 Empirical Example)

**Statement.**
To illustrate, consider the empirical results presented in Table 4.1. The hypothesis "Union membership does not affect wages" is the joint restriction that both coefficients on "Male Union Member" and "Female Union Member" are zero. We calculate the Wald statistic for this joint hypothesis and find $W=23$ (or $F=12.5$ ) with a p-value of $p=0.000$. Thus we reject the null hypothesis in favor of the alternative that at least one of the coefficients is non-zero. This does not mean that both coefficients are non-zero, just that one of the two is non-zero. Therefore examining both the joint Wald statistic and the individual t-statistics is useful for interpretation.

**Note (printed slip).** The text reports W = 23 (or F = 12.5) for a hypothesis of two restrictions; since F = W/q with q = 2, W = 23 corresponds to F = 11.5 (and F = 12.5 to W = 25).

**Note (printed slip).** The text cites Table 4.1 for these results; the wage regression is Table 4.2 (Section 4.19).

**Note (addendum).** Mathematical completion: Writing $ℍ _ {0} : \beta _ {\mathrm{MU}} = 0 \wedge \beta _ {\mathrm{FU}} = 0$ via the $k \times 2$ selector matrix $𝑹 = [e _ {\mathrm{MU}}, e _ {\mathrm{FU}}]$ ($\mathop{\mathrm{rank}}\nolimits(𝑹) = 2$), De Morgan's law gives $ℍ _ {1} : \beta _ {\mathrm{MU}} \neq 0 \vee \beta _ {\mathrm{FU}} \neq 0$. Since $\chi _ {2}^{2} \sim \mathop{\mathrm{Exponential}}\nolimits(1/2)$ (`hansen_2022_probabilitystatistics :: Result (3.16 exponential special case of chi-square)`), $1 - G _ {2}(w) = e^{-w/2}$ for $w \ge 0$, so $W = 23$ yields $p = e^{-11.5} \approx 1.01 \times 10^{-5}$ (and $W = 25$ corresponding to $F = 12.5$ yields $p = e^{-12.5} \approx 3.73 \times 10^{-6}$).

**Note.** The coefficients come from the wage regression of Table 4.2 (Section 4.19). Section 9.9 Wald Tests. Source passage: Ch_09/Ch_09.md, lines 291-291; manuscript p. 231.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (9.9 marital status restrictions)

**Depends on:** Definition (9.9 Wald statistic), Definition (9.9 F version of Wald statistic), Theorem 9.2, Example (Section 4.19 Empirical Example)

**Statement.**
As a second example from the same regression, take the hypothesis that married status has no effect on mean wages for women. This is the joint restriction that the coefficients on "Married Female" and "Formerly Married Female" are zero. The Wald statistic for this hypothesis is $W=6.4(F=3.2)$ with a p-value of 0.04. Such a p-value is typically called "marginally significant" in the sense that it is slightly smaller than 0.05.

**Note (addendum).** Mathematical completion: Using the exact $\chi _ {2}^{2} = \mathop{\mathrm{Exponential}}\nolimits(1/2)$ survival function $1 - G _ {2}(w) = e^{-w/2}$ (`hansen_2022_probabilitystatistics :: Result (3.16 exponential special case of chi-square)`), $W = 6.4$ ($F = W/2 = 3.2$) has asymptotic p-value $p = e^{-3.2} \approx 0.04076 \simeq 0.04 \lt 0.05$ (just above the $5{\char"25}$ critical value $-2\log(0.05) \approx 5.9915$).

**Note.** The joint restriction uses the same wage regression, Table 4.2 (Section 4.19). Section 9.9 Wald Tests. Source passage: Ch_09/Ch_09.md, lines 293-293; manuscript p. 231.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (9.16 restricted-residual Wald statistic)

**Depends on:** Definition (9.9 Wald statistic), Definition (9.16 score statistic)

**Statement.**
More generally, score and score-like statistics can be constructed from first-order conditions evaluated at restricted parameter estimates. Also, when test statistics are constructed using covariance matrix estimators which are calculated using restricted parameter estimates (e.g. restricted residuals) then these are often described as score tests.

An example of the latter is the Wald-type statistic

$$
    W=\left(r(\widehat{\beta})-\theta _ {0}\right)^{\prime}\left(\widehat{𝑹}^{\prime} \widetilde{𝑽} _ {\widehat{\beta}} \widehat{𝑹}\right)^{-1}\left(r(\widehat{\beta})-\theta _ {0}\right)
$$

where the covariance matrix estimate $\widetilde{𝑽} _ {\widehat{\beta}}$ is calculated using the restricted residuals $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta}$. This may be a good choice when $\beta$ and $\theta$ are high-dimensional as in this context there may be worry that the estimator $\widehat{𝑽} _ {\widehat{\beta}}$ is imprecise.

**Note (addendum).** Mathematical completion (proof of null $\chi _ {q}^{2}$ validity and fixed-alternative consistency): Let $\widetilde{\beta}$ be a restricted estimator satisfying $\widetilde{\beta} \xrightarrow{p} \beta _ {0}$ under $ℍ _ {0} : r(\beta _ {0}) = \theta _ {0}$ (e.g. $\widetilde{\beta} _ {\mathrm{cls}}$ or $\widetilde{\beta} _ {\mathrm{emd}}$ under `Assumption 7.2`, `Assumption 7.3` with $r \in C^{1}$ near $\beta _ {0}$, and `Assumption 7.4`), and let $\widetilde{𝑽} _ {\widehat{\beta}} = n^{-1}\widetilde{𝑽} _ {\beta}$ with $\widetilde{𝑽} _ {\beta} := \widehat{𝑸} _ {XX}^{-1}(n^{-1}\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime}\widetilde{e} _ {i}^{2})\widehat{𝑸} _ {XX}^{-1}$. Writing $\widetilde{e} _ {i} = e _ {i} - X _ {i}^{\prime}(\widetilde{\beta} - \beta _ {0})$, Hölder's inequality (`Result (Hölder's Inequality B.31)`) and `Theorem 6.1` give $\frac{1}{n}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{2}\vert\widetilde{e} _ {i}^{2} - e _ {i}^{2}\vert \le 2(\frac{1}{n}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{3}\vert e _ {i}\vert)\Vert\widetilde{\beta} - \beta _ {0}\Vert + (\frac{1}{n}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{4})\Vert\widetilde{\beta} - \beta _ {0}\Vert^{2} \xrightarrow{p} 0$, so $\widetilde{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}$ under $ℍ _ {0}$ (and likewise under Pitman local alternatives $\beta _ {n} = \beta _ {0} + n^{-1/2}d$), implying $W _ {\mathrm{res}} = W + o _ {p}(1) \xrightarrow{d} \chi _ {q}^{2}$. Under a *fixed* alternative $\beta _ {1} \notin B _ {0}$ where $\widetilde{\beta} \xrightarrow{p} \beta^{\ast} \in B _ {0}$ (`Result (8.13 probability limit under a misspecified restriction)`), $\widetilde{𝑽} _ {\beta} \xrightarrow{p} 𝑽 _ {\beta}^{\ast} := 𝑸 _ {XX}^{-1}𝔼[XX^{\prime}(e + X^{\prime}(\beta _ {1} - \beta^{\ast}))^{2}]𝑸 _ {XX}^{-1} \ge 𝑽 _ {\beta}$, so provided $\widehat{𝑹}^{\prime}𝑽 _ {\beta}^{\ast}\widehat{𝑹}$ has positive definite limit $𝑹(\beta _ {1})^{\prime}𝑽 _ {\beta}^{\ast}𝑹(\beta _ {1}) \gt 0$, $W _ {\mathrm{res}}/n \xrightarrow{p} (r(\beta _ {1}) - \theta _ {0})^{\prime}[𝑹(\beta _ {1})^{\prime}𝑽 _ {\beta}^{\ast}𝑹(\beta _ {1})]^{-1}(r(\beta _ {1}) - \theta _ {0}) \gt 0$ remains consistent against fixed alternatives (though with smaller non-local slope than $W$ because $𝑽 _ {\beta}^{\ast} \ge 𝑽 _ {\beta}$).

**Note.** Section 9.16 Score Tests. Source passage: Ch_09/Ch_09.md, lines 606-614; manuscript p. 237.

---

### Example (9.17 powers of the mean)

**Depends on:** Definition (9.9 Wald statistic)

**Statement.**
While the $t$ and Wald tests work well when the hypothesis is a linear restriction on $\beta$, they can work quite poorly when the restrictions are nonlinear. This can be seen by a simple example introduced by Lafontaine and White (1986). Take the model $Y \sim \mathrm{\nobreakspace N}\left(\beta, \sigma^{2}\right)$ and consider the hypothesis $ℍ _ {0}: \beta=1$. Let $\widehat{\beta}$ and $\widehat{\sigma}^{2}$ be the sample mean and variance of $Y$. The standard Wald statistic to test $ℍ _ {0}$ is

$$
    W=n \frac{(\widehat{\beta}-1)^{2}}{\widehat{\sigma}^{2}} .
$$

Notice that $ℍ _ {0}$ is equivalent to the hypothesis $ℍ _ {0}(s): \beta^{s}=1$ for any positive integer $s$. Letting $r(\beta)=$ $\beta^{s}$, and noting $𝑹=s \beta^{s-1}$, we find that the Wald statistic to test $ℍ _ {0}(s)$ is

$$
    W _ {s}=n \frac{\left(\widehat{\beta}^{s}-1\right)^{2}}{\widehat{\sigma}^{2} s^{2} \widehat{\beta}^{2 s-2}} .
$$

While the hypothesis $\beta^{s}=1$ is unaffected by the choice of $s$, the statistic $W _ {s}$ varies with $s$. This is an unfortunate feature of the Wald statistic.

To demonstrate this effect, we have plotted in Figure 9.2 the Wald statistic $W _ {s}$ as a function of $s$, setting $n / \widehat{\sigma}^{2}=10$. The increasing line is for the case $\widehat{\beta}=0.8$. The decreasing line is for the case $\widehat{\beta}=1.6$. It is easy to see that in each case there are values of $s$ for which the test statistic is significant relative to asymptotic critical values, while there are other values of $s$ for which the test statistic is insignificant. This is distressing because the choice of $s$ is arbitrary and irrelevant to the actual hypothesis.

Our first-order asymptotic theory is not useful to help pick $s$, as $W _ {s} \underset{d}{\longrightarrow} \chi _ {1}^{2}$ under $ℍ _ {0}$ for any $s$. This is a context where **Monte Carlo simulation** can be quite useful as a tool to study and compare the exact distributions of statistical procedures in finite samples. The method uses random simulation to create artificial datasets to which we apply the statistical tools of interest. This produces random draws from the statistic's sampling distribution. Through repetition, features of this distribution can be calculated.

In the present context of the Wald statistic, one feature of importance is the Type I error of the test using the asymptotic 5\% critical value 3.84 – the probability of a false rejection, $ℙ\left[W _ {s}\gt3.84 \mid \beta=1\right]$. Given the simplicity of the model this probability depends only on $s, n$, and $\sigma^{2}$. In Table 9.2 we report the results of a Monte Carlo simulation where we vary these three parameters. The value of $s$ is varied from 1 to 10, $n$ is varied among 20, 100, and 500, and $\sigma$ is varied among 1 and 3. The table reports the simulation estimate of the Type I error probability from 50,000 random samples. Each row of the table corresponds to a different value of $s$ – and thus corresponds to a particular choice of test statistic. The second through seventh columns contain the Type I error probabilities for different combinations of $n$ and $\sigma$. These probabilities are calculated as the percentage of the 50,000 simulated Wald statistics $W _ {s}$ which are larger than 3.84. The null hypothesis $\beta^{s}=1$ is true so these probabilities are Type I error.

To interpret the table remember that the ideal Type I error probability is 5\% (.05) with deviations indicating distortion. Type I error rates between 3\% and 8\% are considered reasonable. Error rates above 10\% are considered excessive. Rates above 20\% are unacceptable. When comparing statistical procedures we compare the rates row by row, looking for tests for which rejection rates are close to 5\% and rarely fall outside of the 3\%-8\% range. For this particular example the only test which meets this criterion is the conventional $W=W _ {1}$ test. Any other $s$ leads to a test with unacceptable Type I error probabilities.

In Table 9.2 you can also see the impact of variation in sample size. In each case the Type I error probability improves towards 5\% as the sample size $n$ increases. There is, however, no magic choice of $n$ for which all tests perform uniformly well. Test performance deteriorates as $s$ increases which is not surprising given the dependence of $W _ {s}$ on $s$ as shown in Figure 9.2.

*[Figure 9.2: image not reproduced; see manuscript p. 239.]*
Figure 9.2: Wald Statistic as a Function of $s$

In this example it is not surprising that the choice $s=1$ yields the best test statistic. Other choices are arbitrary and would not be used in practice. While this is clear in this particular example, in other examples natural choices are not obvious and the best choices may be counter-intuitive.

Table 9.2: Type I Error Probability of Asymptotic 5\% $W(s)$ Test

| $s$ | $\sigma=1$ | &nbsp; | &nbsp; | $\sigma=3$ | &nbsp; | &nbsp; |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| &nbsp; | $n=20$ | $n=100$ | $n=500$ | $n=20$ | $n=100$ | $n=500$ |
| 1 | 0.05 | 0.05 | 0.05 | 0.05 | 0.05 | 0.05 |
| 2 | 0.07 | 0.06 | 0.05 | 0.14 | 0.08 | 0.06 |
| 3 | 0.09 | 0.06 | 0.05 | 0.21 | 0.12 | 0.07 |
| 4 | 0.12 | 0.07 | 0.05 | 0.25 | 0.15 | 0.08 |
| 5 | 0.14 | 0.08 | 0.06 | 0.27 | 0.18 | 0.10 |
| 6 | 0.16 | 0.09 | 0.06 | 0.30 | 0.20 | 0.12 |
| 7 | 0.18 | 0.10 | 0.06 | 0.32 | 0.22 | 0.13 |
| 8 | 0.20 | 0.12 | 0.07 | 0.33 | 0.24 | 0.14 |
| 9 | 0.21 | 0.13 | 0.07 | 0.34 | 0.25 | 0.16 |
| 10 | 0.23 | 0.14 | 0.08 | 0.35 | 0.26 | 0.17 |


Rejection frequencies from 50,000 simulated random samples.

**Note (addendum).** Mathematical completion (algebraic proof of Lafontaine and White (1986) divergence/vanishing as $s$ varies): Note first that on $ℝ$, $ℍ _ {0}(s) : \beta^{s} = 1$ equals $\lbrace\beta = 1\rbrace$ for *odd* integers $s \ge 1$, whereas for *even* $s$ it equals $\lbrace\beta \in \lbrace-1, 1\rbrace\rbrace$ unless the parameter space is restricted to ${\beta \gt 0}$ (and $\widehat{\sigma}^{2} \gt 0$, $\widehat{\beta} \neq 0$ are needed for $W _ {s}$ to be finite). For any realization with $\widehat{\beta} \gt 0$ and $\widehat{\sigma}^{2} \gt 0$, factor $W _ {s} = \frac{n\widehat{\beta}^{2}}{\widehat{\sigma}^{2}}[g _ {\widehat{\beta}}(s)]^{2}$ for continuous $s \gt 0$, where $g _ {b}(s) := \frac{1 - b^{-s}}{s}$. Differentiating with respect to $s$ and setting $u := s\log b$ gives $g _ {b}^{\prime}(s) = \frac{b^{-s}(s\log b + 1) - 1}{s^{2}} = \frac{e^{-u}(u + 1) - 1}{s^{2}} \lt 0$ for every $b \neq 1$ and $s \gt 0$ (since $e^{u} \gt 1 + u$ for all $u \neq 0$): (i) when $0 \lt \widehat{\beta} \lt 1$ ($u \lt 0$, e.g. $\widehat{\beta} = 0.8$ with $n/\widehat{\sigma}^{2} = 10$ in Figure 9.2), $g _ {\widehat{\beta}}(s) \lt 0$ and $g _ {\widehat{\beta}}^{\prime}(s) \lt 0$ imply $\vert g _ {\widehat{\beta}}(s)\vert = \frac{\widehat{\beta}^{-s} - 1}{s}$ is **strictly increasing** in $s \in (0, \infty)$ with $\lim _ {s \to +\infty} W _ {s} = +\infty$ exponentially fast ($W _ {1} = 0.40$ vs $W _ {10} \approx 5.56 \gt 3.84$); (ii) when $\widehat{\beta} \gt 1$ ($u \gt 0$, e.g. $\widehat{\beta} = 1.6$ with $n/\widehat{\sigma}^{2} = 10$), $g _ {\widehat{\beta}}(s) \gt 0$ and $g _ {\widehat{\beta}}^{\prime}(s) \lt 0$ imply $W _ {s}$ is **strictly decreasing** in $s \in (0, \infty)$ with $\lim _ {s \to 0^{+}} W _ {s} = \frac{n}{\widehat{\sigma}^{2}}(\widehat{\beta}\log\widehat{\beta})^{2}$ (${\approx 5.66 \gt 3.84}$, $W _ {1} = 3.60$) and $\lim _ {s \to +\infty} W _ {s} = 0$ ($W _ {10} \approx 0.25$). Thus for *every* sample with $0 \lt \widehat{\beta} \neq 1$, continuous real exponents $s \gt 0$ sweep $W _ {s}$ across $(0, \infty)$ on $(0, 1)$ (and integer $s \ge 1$ make $W _ {s}$ arbitrarily large whenever $0 \lt \widehat{\beta} \lt 1$ and arbitrarily close to ${0}$ whenever $\widehat{\beta} \gt 1$); under $\beta = 1$, writing $\widehat{\beta} = 1 + \frac{\sigma}{\sqrt{n}}Z _ {n}$ yields $\sqrt{W _ {s}} = \vert Z _ {n} - \frac{s - 1}{2}\frac{\sigma}{\sqrt{n}}Z _ {n}^{2} + O _ {p}(n^{-1})\vert$, whose quadratic downward bias on $Z _ {n} \lt 0$ (amplified when $\widehat{\beta}$ nears ${0}$ so $\widehat{\beta}^{2s-2} \approx 0$) drives the severe finite-sample Type I error inflation in Table 9.2.

**Note.** Section 9.17 Problems with Tests of Nonlinear Hypotheses. Source passage: Ch_09/Ch_09.md, lines 618-645, 675-692; manuscript p. 238-240.

**Note (references).** (1) Lafontaine, Francine and Kenneth J. White (1986): “Obtaining any Wald statistic you want,” *Economics Letters*, 21, 35-40. · [DOI 10.1016/0165-1765(86)90117-5](https://doi.org/10.1016/0165-1765%2886%2990117-5)

---

### Example (9.17 ratio of coefficients)

**Depends on:** Definition (9.9 Wald statistic), Definition (9.2 absolute t-statistic)

**Statement.**
This point can be illustrated through an example based on Gregory and Veall (1985). Take the model

$$
    Y =\beta _ {0}+X _ {1} \beta _ {1}+X _ {2} \beta _ {2}+e \qquad (9.14)
$$

$$
    𝔼[X e] =0
$$

and the hypothesis $ℍ _ {0}: \frac{\beta _ {1}}{\beta _ {2}}=\theta _ {0}$ where $\theta _ {0}$ is a known constant. Equivalently, define $\theta=\beta _ {1} / \beta _ {2}$ so the hypothesis can be stated as $ℍ _ {0}: \theta=\theta _ {0}$.

Let $\widehat{\beta}=\left(\widehat{\beta} _ {0}, \widehat{\beta} _ {1}, \widehat{\beta} _ {2}\right)$ be the least squares estimator of (9.14), let $\widehat{𝑽} _ {\widehat{\beta}}$ be an estimator of the covariance matrix for $\widehat{\beta}$ and set $\widehat{\theta}=\widehat{\beta} _ {1} / \widehat{\beta} _ {2}$. Define

$$
    \widehat{𝑹} _ {1}=\left(\begin{array}{c}
    0 \cr
    \frac{1}{\widehat{\beta} _ {2}} \cr
    -\frac{\widehat{\beta} _ {1}}{\widehat{\beta} _ {2}^{2}}
    \end{array}\right)
$$

so that the standard error for $\widehat{\theta}$ is $s(\widehat{\theta})=\left(\widehat{𝑹} _ {1}^{\prime} \widehat{𝑽} _ {\widehat{\beta}} \widehat{𝑹} _ {1}\right)^{1 / 2}$. In this case a t-statistic for $ℍ _ {0}$ is

$$
    T _ {1}=\frac{\left(\frac{\widehat{\beta} _ {1}}{\widehat{\beta} _ {2}}-\theta _ {0}\right)}{s(\widehat{\theta})} .
$$

An alternative statistic can be constructed through reformulating the null hypothesis as

$$
    ℍ _ {0}: \beta _ {1}-\theta _ {0} \beta _ {2}=0 .
$$

A t-statistic based on this formulation of the hypothesis is

$$
    T _ {2}=\frac{\widehat{\beta} _ {1}-\theta _ {0} \widehat{\beta} _ {2}}{\left(𝑹 _ {2}^{\prime} \widehat{𝑽} _ {\widehat{\beta}} 𝑹 _ {2}\right)^{1 / 2}}
$$

where

$$
    𝑹 _ {2}=\left(\begin{array}{c}
    0 \cr
    1 \cr
    -\theta _ {0}
    \end{array}\right) .
$$

To compare $T _ {1}$ and $T _ {2}$ we perform another simple Monte Carlo simulation. We let $X _ {1}$ and $X _ {2}$ be mutually independent $\mathrm{N}(0,1)$ variables, $e$ be an independent $\mathrm{N}\left(0, \sigma^{2}\right)$ draw with $\sigma=3$, and normalize $\beta _ {0}=0$ and $\beta _ {1}=1$. This leaves $\beta _ {2}$ as a free parameter along with sample size $n$. We vary $\beta _ {2}$ among 0.1, 0.25, 0.50, 0.75, and 1.0 and $n$ among 100 and 500.

The one-sided Type I error probabilities $ℙ[T\lt-1.645]$ and $ℙ[T\gt1.645]$ are calculated from 50,000 simulated samples. The results are presented in Table 9.3. Ideally, the entries in the table should be 0.05. However, the rejection rates for the $T _ {1}$ statistic diverge greatly from this value, especially for small values of $\beta _ {2}$. The left tail probabilities $ℙ\left[T _ {1}\lt-1.645\right]$ greatly exceed 5\%, while the right tail probabilities $ℙ\left[T _ {1}\gt1.645\right]$ are close to zero in most cases. In contrast, the rejection rates for the $T _ {2}$ statistic are invariant to the value of $\beta _ {2}$ and equal 5\% for both sample sizes. The implication of Table 9.3 is that the two t-ratios have dramatically different sampling behavior.

Table 9.3: Type I Error Probability of Asymptotic 5\% t-tests

| $\beta _ {2}$ | $n=100$ | &nbsp; | &nbsp; | &nbsp; | $n=500$ | &nbsp; | &nbsp; | &nbsp; |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| &nbsp; | $ℙ(T\lt-1.645)$ | &nbsp; | $ℙ(T\gt1.645)$ | &nbsp; | $ℙ(T\lt-1.645)$ | &nbsp; | $ℙ(T\gt1.645)$ | &nbsp; |
| &nbsp; | $T _ {1}$ | $T _ {2}$ | $T _ {1}$ | $T _ {2}$ | $T _ {1}$ | $T _ {2}$ | $T _ {1}$ | $T _ {2}$ |
| 0.10 | 0.47 | 0.05 | 0.00 | 0.05 | 0.28 | 0.05 | 0.00 | 0.05 |
| 0.25 | 0.27 | 0.05 | 0.00 | 0.05 | 0.16 | 0.05 | 0.00 | 0.05 |
| 0.50 | 0.14 | 0.05 | 0.00 | 0.05 | 0.12 | 0.05 | 0.00 | 0.05 |
| 0.75 | 0.03 | 0.05 | 0.00 | 0.05 | 0.08 | 0.05 | 0.01 | 0.05 |
| 1.00 | 0.00 | 0.05 | 0.00 | 0.05 | 0.03 | 0.05 | 0.03 | 0.05 |


Rejection frequencies from 50,000 simulated random samples.

**Note (addendum).** Mathematical completion (algebraic proof of the Table 9.3 tail asymmetry in Gregory and Veall (1985) and exact pivotality of $T _ {2}$): First, $ℍ _ {0} : \beta _ {1}/\beta _ {2} = \theta _ {0}$ requires $\beta _ {2} \neq 0$ (and $T _ {1}$ requires $\widehat{\beta} _ {2} \neq 0$), whereas $\beta _ {1} - \theta _ {0}\beta _ {2} = 0$ is defined on all of $ℝ^{3}$. Second, in the normal Monte Carlo DGP ($\beta _ {1} = 1, \beta _ {2} \gt 0, \theta _ {0} = 1/\beta _ {2} \gt 0$, independent $X _ {1}, X _ {2} \sim \mathrm{N}(0, 1)$ and $e \sim \mathrm{N}(0, \sigma^{2})$ with $\sigma = 3$), conditional on $𝑿$ (`Theorem 5.8`), $T _ {2}$ computed with the homoskedastic covariance estimator has an **exact** Student $t _ {n-3}$ null distribution completely free of $(\beta _ {1}, \beta _ {2}, \sigma^{2})$, explaining why $ℙ[T _ {2} \lt -1.645] = ℙ[T _ {2} \gt 1.645] = ℙ[t _ {n-3} \gt 1.645] \approx 0.0516$ ($n = 100$) and ${0.0503}$ ($n = 500$) across every row of Table 9.3! By contrast, using the diagonal population approximation $\widehat{𝑽} _ {\widehat{\beta},(1,2)} \approx \tau^{2}𝑰 _ {2}$ ($\tau = \sigma/\sqrt{n} = 0.30$ at $n = 100$), $s(\widehat{\theta}) \approx \frac{\tau}{\widehat{\beta} _ {2}^{2}}\sqrt{\widehat{\beta} _ {1}^{2} + \widehat{\beta} _ {2}^{2}}$ gives $T _ {1} \approx \frac{\mathop{\mathrm{sgn}}\nolimits(\widehat{\beta} _ {2})(\widehat{\beta} _ {1} - \theta _ {0}\widehat{\beta} _ {2})\vert\widehat{\beta} _ {2}\vert}{\tau\sqrt{\widehat{\beta} _ {1}^{2} + \widehat{\beta} _ {2}^{2}}}$: on the high-probability event $\lbrace\widehat{\beta} _ {1} \gt 0\rbrace$ ($ℙ[\widehat{\beta} _ {1} \gt 0] \approx \Phi(1/0.30) = 0.9996$), $T _ {1}$ can be positive *only* when $0 \lt \widehat{\beta} _ {2} \lt \beta _ {2}\widehat{\beta} _ {1}$, where setting $u := \widehat{\beta} _ {2}/\widehat{\beta} _ {1} \gt 0$ yields the deterministic ceiling $T _ {1} \approx \frac{\widehat{\beta} _ {1}}{\tau}\frac{u(1 - \theta _ {0}u)}{\sqrt{1 + u^{2}}} \lt \frac{\widehat{\beta} _ {1}}{\tau}\max _ {u \gt 0}[u(1 - \theta _ {0}u)] = \frac{\beta _ {2}\widehat{\beta} _ {1}}{4\tau}$! At $\beta _ {2} = 0.10, n = 100$ ($\tau = 0.30$), this upper bound is $\frac{\widehat{\beta} _ {1}}{12}$, so $T _ {1} \gt 1.645$ would require $\widehat{\beta} _ {1} \gt 19.74$ (${\gt 62}$ standard deviations above ${1}$), proving why $ℙ[T _ {1} \gt 1.645] \approx 0.00$, whereas *both* $\lbrace\widehat{\beta} _ {2} \gt \beta _ {2}\widehat{\beta} _ {1}\rbrace$ and the sign-flip event $\lbrace\widehat{\beta} _ {2} \lt 0 \lt \widehat{\beta} _ {1}\rbrace$ (probability $\approx \Phi(-0.10/0.30) \approx 0.37$, where $\widehat{\beta} _ {1}/\widehat{\beta} _ {2} \lt 0 \lt \theta _ {0}$) push $T _ {1}$ negative and inflate $ℙ[T _ {1} \lt -1.645] \approx 0.47$ (Nelson and Savin (1990)).

**Note.** Section 9.17 Problems with Tests of Nonlinear Hypotheses. Source passage: Ch_09/Ch_09.md, lines 647-673, 694-718, 722-735; manuscript p. 239-241.

**Note (references).** (1) Gregory, Allan W. and Michael R. Veall (1985): “On formulating Wald tests of nonlinear restrictions,” *Econometrica*, 53, 1465-1468. · [DOI 10.2307/1913221](https://doi.org/10.2307/1913221) (2) Nelson, Forrest D. and N. E. Savin (1990): “The danger of extrapolating asymptotic local power,” *Econometrica*, 58, 977-981. · [DOI 10.2307/2938360](https://doi.org/10.2307/2938360)

---

[Next part](part_02.md)
