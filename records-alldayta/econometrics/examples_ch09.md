# Econometrics: Hypothesis Testing, examples

Records of *Econometrics* by Bruce E. Hansen (Princeton University Press, 2022). They follow the manuscript that the author made public, dated 7 September 2021: theorem, equation, exercise and page numbers are the manuscript's and can differ from the printed book.

### Example (9.1 union wage hypothesis)

**Depends on:** Definition 9.1, Example (Section 4.19 Empirical Example)

**Statement.**
To be specific, take our example of wage determination and consider the question: Does union membership affect wages? We can turn this into a hypothesis test by specifying the null as the restriction that a coefficient on union membership is zero in a wage regression. Consider, for example, the estimates reported in Table 4.1. The coefficient for "Male Union Member" is 0.095 (a wage premium of 9.5\%) and the coefficient for "Female Union Member" is 0.022 (a wage premium of $2.2 \%$ ). These are estimates, not the true values. The question is: Are the true coefficients zero? To answer this question the testing method asks the question: Are the observed estimates compatible with the hypothesis, in the sense that the deviation from the hypothesis can be reasonably explained by stochastic variation? Or are the observed estimates incompatible with the hypothesis, in the sense that that the observed estimates would be highly unlikely if the hypothesis were true?

**Note (printed slip).** The text cites Table 4.1 for these estimates; the wage regression is Table 4.2 (Section 4.19), which gives 0.023 for “Female Union Member” (the value used in Section 9.6), not the 0.022 printed here.

**Note (addendum).** Mathematical completion: In a semi-logarithmic CEF $\mathbb{E}[\log(\mathit{wage}) \mid X] = X^{\prime}\beta$ with conditional error distribution invariant to the binary union indicator, the exact proportional wage premium is $\exp(\beta_{j}) - 1$ (`Result (2.4 percentage differences and logarithms)`, giving $\exp(0.095) - 1 \approx 9.97\%$ for men and $\exp(0.023) - 1 \approx 2.33\%$ for women in Table 4.2 of `Example (Section 4.19 Empirical Example)`), and strict monotonicity of $\beta_{j} \mapsto \exp(\beta_{j}) - 1$ ensures $\exp(\beta_{j}) - 1 = 0 \iff \beta_{j} = 0$.

**Note.** Section 9.1 Hypotheses. Source passage: Ch_09/Ch_09.md, lines 44-44; manuscript p. 222.

---

### Example (9.3 normal critical value)

**Depends on:** Definition (9.3 significance level and asymptotic critical value), Definition (9.2 absolute t-statistic)

**Statement.**
For example, since $2(1-\Phi(1.96))=0.05$ it follows that the 5\% asymptotic critical value for the absolute t-statistic is $c=1.96$. Calculation of normal critical values is done numerically in statistical software. For example, in MATLAB the command is `norminv(1-α/2)`.

**Note (addendum).** Mathematical completion: Solving $2(1 - \Phi(c)) = 0.05 \iff \Phi(c) = 0.975$ via the strictly increasing bijection $\Phi : \mathbb{R} \to (0, 1)$ gives the exact critical value $c = \Phi^{-1}(0.975) \approx 1.95996398$, whereas at the rounded ${1.96}$ we have $2(1 - \Phi(1.96)) \approx 0.04999579 \simeq 0.05$.

**Note.** Section 9.3 Type I Error. Source passage: Ch_09/Ch_09.md, lines 112-112; manuscript p. 224.

---

### Example (9.5 randomized test with trivial power)

**Depends on:** Definition (9.3 Type I error and size), Definition (9.5 Type II error and power)

**Statement.**
It is important to consider the power of a test when interpreting hypothesis tests as an overly narrow focus on size can lead to poor decisions. For example, it is easy to design a test which has perfect size yet has trivial power. Specifically, for any hypothesis we can use the following test: Generate a random variable $U \sim U[0,1]$ and reject $\mathbb{H}_{0}$ if $U<\alpha$. This test has exact size of $\alpha$. Yet the test also has power precisely equal to $\alpha$. When the power of a test equals the size we say that the test has **trivial power**. Nothing is learned from such a test.

**Note (addendum).** Mathematical completion: Formally, adjoining an auxiliary uniform variable $U \sim \mathrm{U}[0, 1]$ independent of the sample $(Y_{1}, X_{1}), \dots, (Y_{n}, X_{n})$ on the product space $(\mathcal{X}_{n} \times [0, 1],\, P^{\otimes n} \otimes \mathrm{Leb})$ defines the randomized test $\phi(\text{data}, U) = \mathbb{1}\{U < \alpha\}$, which satisfies $(P^{\otimes n} \otimes \mathrm{Leb})(U < \alpha) = \mathrm{Leb}([0, \alpha)) = \alpha$ for *every* $P \in \mathcal{P}$; thus its uniform finite-sample size is $\sup_{P \in \mathcal{P}_{0}}\pi(P) = \alpha$ and its power is identically $\pi(P) = \alpha$ across $\mathcal{P}_{1}$ (forming the constant lower benchmark defining unbiased tests $\pi(P) \ge \alpha$).

**Note.** Section 9.5 Type II Error and Power. Source passage: Ch_09/Ch_09.md, lines 153-153; manuscript p. 225.

---

### Example (9.6 union wage significance)

**Depends on:** Example (9.1 union wage hypothesis), Definition (9.6 statistical significance), Definition (9.2 absolute t-statistic), Definition (9.5 Type II error and power), Example (Section 4.19 Empirical Example)

**Statement.**
Let us return to the example about the union wage premium as measured in Table 4.1. The absolute t-statistic for the coefficient on "Male Union Member" is ${0.095} / 0.020=4.7$, which is greater than the $5 \%$ asymptotic critical value of 1.96. Therefore we reject the hypothesis that union membership does not affect wages for men. In this case we can say that union membership is statistically significant for men. However, the absolute t-statistic for the coefficient on "Female Union Member" is ${0.023} / 0.020=1.2$, which is less than 1.96 and therefore we do not reject the hypothesis that union membership does not affect wages for women. In this case we find that membership for women is not statistically significant.

When a test accepts a null hypothesis (when a test is not statistically significant) a common misinterpretation is that this is evidence that the null hypothesis is true. This is incorrect. Failure to reject is by itself not evidence. Without an analysis of power we do not know the likelihood of making a Type II error and thus are uncertain. In our wage example it would be a mistake to write that "the regression finds that female union membership has no effect on wages". This is an incorrect and most unfortunate interpretation. The test has failed to reject the hypothesis that the coefficient is zero but that does not mean that the coefficient is actually zero.

**Note (printed slip).** The text cites Table 4.1; the union coefficients and standard errors are in Table 4.2 (Section 4.19). Section 9.1 quotes the “Female Union Member” coefficient as 0.022, but Table 4.2 gives the 0.023 used here.

**Note (addendum).** Mathematical completion: At the Table 4.2 figures (`Example (Section 4.19 Empirical Example)`), ${0.095}/0.020 = 4.75 > 1.96$ ($p = 2(1 - \Phi(4.75)) \approx 2.03 \times 10^{-6}$) and ${0.023}/0.020 = 1.15 < 1.96$ ($p = 2(1 - \Phi(1.15)) \approx 0.2501$). Crucially, the $95\%$ confidence interval for the female union coefficient is $0.023 \pm 1.96(0.020) = [-0.0162, 0.0622]$, which includes positive wage effects exceeding $6\%$, and by `Theorem 9.10` a true premium of $\theta = 0.020$ (${\delta \approx 1}$) has two-sided $5\%$ asymptotic power $\Phi(1 - 1.96) + \Phi(-1 - 1.96) \approx 0.170$, i.e. an $83\%$ Type II error probability of failing to reject $\theta = 0$.

**Note.** Section 9.6 Statistical Significance. Source passage: Ch_09/Ch_09.md, lines 165-167; manuscript p. 226.

---

### Example (9.6 economic significance of wages)

**Depends on:** Definition (9.6 statistical significance)

**Statement.**
In our wage regression example we might consider wage effects of 1\% magnitude or less as being "close to zero". In a log wage regression this corresponds to a dummy variable with a coefficient less than 0.01. If the standard error is sufficiently small (less than 0.005) then a coefficient estimate of 0.01 will be statistically significant but not economically significant. This occurs frequently in applications with very large sample sizes where standard errors can be quite small.

The solution is to focus whenever possible on confidence intervals and the economic meaning of the coefficients. For example, if the coefficient estimate is 0.005 with a standard error of 0.002 then a 95\% confidence interval would be [0.001, 0.009] indicating that the true effect is likely between 0\% and 1\%, and hence is slightly positive but small. This is much more informative than the misleading statement "the effect is statistically positive".

**Note (addendum).** Mathematical completion: Numerically, when $\widehat{\theta} = 0.01$ and $s(\widehat{\theta}) < 0.005$, $\vert T(0)\vert = 0.01/s(\widehat{\theta}) > 2 > \Phi^{-1}(0.975) \approx 1.960$; for $\widehat{\theta} = 0.005$ and $s(\widehat{\theta}) = 0.002$, $\vert T(0)\vert = 2.5 > 1.96$ ($p \approx 0.0124$) while $\widehat{\theta} \pm 1.96\,s(\widehat{\theta}) = [0.00108, 0.00892] \simeq [0.001, 0.009] \subset (0, 0.01)$, certifying both $\theta > 0$ and practical smallness $\vert\theta\vert < 0.01$ (whereas formally testing substantive negligibility against $\vert\theta\vert < \Delta$ at level $\alpha$ via Schuirmann's (1987) two one-sided tests rejects $\vert\theta\vert \ge \Delta$ iff $[\widehat{\theta} - \Phi^{-1}(1 - \alpha)s(\widehat{\theta}),\, \widehat{\theta} + \Phi^{-1}(1 - \alpha)s(\widehat{\theta})] \subset (-\Delta, \Delta)$).

**Note.** Section 9.6 Statistical Significance. Source passage: Ch_09/Ch_09.md, lines 172-174; manuscript p. 226-227.

**Note (references).** (1) Schuirmann, Donald J. (1987): “A comparison of the two one-sided tests procedure and the power approach for assessing the equivalence of average bioavailability,” *Journal of Pharmacokinetics and Biopharmaceutics*, 15, 657-680. · [DOI 10.1007/BF01068419](https://doi.org/10.1007/BF01068419)

---

### Example (9.7 marriage wage t-statistics)

**Depends on:** Definition (9.2 absolute t-statistic), Definition (9.3 significance level and asymptotic critical value), Example (Section 4.19 Empirical Example)

**Statement.**
Continuing with the wage regression estimates reported in Table 4.1, consider another question: Does marriage status affect wages? To test the hypothesis that marriage status has no effect on wages, we examine the t-statistics for the coefficients on "Married Male" and "Married Female" in Table 4.1, which are ${0.211} / 0.010=22$ and ${0.016} / 0.010=1.7$, respectively. The first exceeds the asymptotic 5\% critical value of 1.96 so we reject the hypothesis for men. The second is smaller than 1.96 so we fail to reject the hypothesis for women. Taking a second look at the statistics we see that the statistic for men (22) is exceptionally high and that for women (1.7) is only slightly below the critical value. Suppose that the t-statistic for women were slightly increased to 2.0 . This is larger than the critical value so would lead to the decision "Reject $\mathbb{H}_{0}$ " rather than "Accept $\mathbb{H}_{0}$ ". Should we really be making a different decision if the t-statistic is 2.0 rather than 1.7? The difference in values is small, shouldn't the difference in the decision be also small? Thinking through these examples it seems unsatisfactory to simply report "Accept $\mathbb{H}_{0}$ " or "Reject $\mathbb{H}_{0}$ ". These two decisions do not summarize the evidence. Instead, the magnitude of the statistic $T$ suggests a "degree of evidence" against $\mathbb{H}_{0}$. How can we take this into account?

**Note (printed slip).** At the printed precision the quotients are 0.211/0.010 = 21.1 and 0.016/0.010 = 1.6, not 22 and 1.7. The reported t-statistics evidently use unrounded estimates: the p-value 0.094 given later in the section for “Married Female” corresponds to a t-statistic of about 1.67.

**Note (printed slip).** The text cites Table 4.1 for the marriage coefficients; they are in Table 4.2 (Section 4.19).

**Note (addendum).** Mathematical completion: Mathematically, the binary decision map $t \mapsto \mathbb{1}\{\vert t\vert > c\}$ is discontinuous at $\vert t\vert = c = \Phi^{-1}(0.975) \approx 1.960$, whereas the asymptotic p-value $t \mapsto 2(1 - \Phi(\vert t\vert))$ is smooth ($C^{\infty}$ on $\mathbb{R} \setminus \{0\}$) and strictly decreasing in $\vert t\vert$; inverting $p = 0.094 = 2(1 - \Phi(\vert T\vert))$ from `Example (9.7 marriage wage p-values)` recovers the unrounded t-statistic $\vert T\vert = \Phi^{-1}(1 - 0.047) \approx 1.6747 \simeq 1.7$.

**Note.** Section 9.7 P-Values. Source passage: Ch_09/Ch_09.md, lines 178-178; manuscript p. 227.

---

### Example (9.7 marriage wage p-values)

**Depends on:** Example (9.7 marriage wage t-statistics), Definition (9.7 asymptotic p-value)

**Statement.**
Returning to our empirical example, for the test that the coefficient on "Married Male" is zero the p-value is 0.000. This means that it would be nearly impossible to observe a t-statistic as large as 22 when the true value of the coefficient is zero. When presented with such evidence we can say that we "strongly reject" the null hypothesis, that the test is "highly significant", or that "the test rejects at any conventional critical value". In contrast, the p-value for the coefficient on "Married Female" is 0.094. In this context it is typical to say that the test is "close to significant", meaning that the p-value is larger than 0.05, but not too much larger.

**Note (addendum).** Mathematical completion: For $\vert T\vert = 22$, the Gaussian Mills-ratio upper bound $2(1 - \Phi(t)) \le \sqrt{2/\pi}\,t^{-1}e^{-t^{2}/2}$ (`Result (Gaussian Tail Inequality (Chernoff Bound) B.39)`, `hansen_2022_probabilitystatistics :: Exercise 5.10`) yields $p = 2(1 - \Phi(22)) \approx 2.95 \times 10^{-107}$ (and even at the rounded quotient ${21.1}$, $2(1 - \Phi(21.1)) \approx 8.0 \times 10^{-99}$), justifying $p = 0.000$ to three decimal places, while $2(1 - \Phi(1.6747)) = 0.0940$.

**Note.** Section 9.7 P-Values. Source passage: Ch_09/Ch_09.md, lines 210-210; manuscript p. 228.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (9.8 marriage wage intervals)

**Depends on:** Example (9.7 marriage wage p-values)

**Statement.**
For example, consider the question about the effect of marriage status on mean log wages. We had found that the effect is "highly significant" for men and "close to significant" for women. Now, let's construct asymptotic 95\% confidence intervals for the coefficients. The one for men is [0.19, 0.23] and that for women is [-0.00, 0.03]. This shows that average wages for married men are about 19-23\% higher than for unmarried men, which is substantial, while the difference for women is about 0-3\%, which is small. These *magnitudes* are more informative than the results of the hypothesis tests.

**Note (addendum).** Mathematical completion: From Table 4.2 (`Example (Section 4.19 Empirical Example)`: $\widehat{\beta}_{\mathrm{MM}} = 0.211, s = 0.010$; $\widehat{\beta}_{\mathrm{MF}} = 0.016, s = 0.010$), (7.35) gives $0.211 \pm 1.96(0.010) = [0.1914, 0.2306] \simeq [0.19, 0.23]$ (corresponding to exact percentage wage differentials $e^{\beta} - 1 \in [21.1\%, 25.9\%]$ by `Result (2.4 percentage differences and logarithms)`) and $0.016 \pm 1.96(0.010) = [-0.0036, 0.0356] \simeq [-0.00, 0.03]$ (which contains ${0}$, matching $p = 0.094 \ge 0.05$ by `Definition (9.19 test statistic inversion)`).

**Note.** Section 9.8 t-ratios and the Abuse of Testing. Source passage: Ch_09/Ch_09.md, lines 243-243; manuscript p. 229.

---

### Example (9.9 eight-restriction p-value)

**Depends on:** Theorem 9.2, Definition (9.7 asymptotic p-value)

**Statement.**
The asymptotic p-value for $W$ is $p=1-G_{q}(W)$, and this is particularly useful when testing multiple restrictions. For example, if you write that a Wald test on eight restrictions $(q=8)$ has the value $W=11.2$ it is difficult for a reader to assess the magnitude of this statistic unless they have quick access to a statistical table or software. Instead, if you write that the p-value is $p=0.19$ (as is the case for $W=11.2$ and $q=8$ ) then it is simple for a reader to interpret its magnitude as "insignificant". To calculate the asymptotic p-value for a Wald statistic in MATLAB use the command `1-chi2cdf(w,q)`.

**Note (addendum).** Mathematical completion: Because $\chi_{8}^{2} \sim \operatorname{Gamma}(4, 1/2)$ has integer shape $q/2 = 4$ (`hansen_2022_probabilitystatistics :: Result (3.17 gamma special cases and rescaling)`), integration by parts gives the exact closed-form survival function $1 - G_{8}(w) = e^{-w/2}\sum_{m=0}^{3}\frac{(w/2)^{m}}{m!}$ for $w \ge 0$; evaluating at $w = 11.2$ ($w/2 = 5.6$) yields $p = e^{-5.6}(1 + 5.6 + \frac{5.6^{2}}{2} + \frac{5.6^{3}}{6}) = e^{-5.6}(51.562\overline{6}) \approx 0.19046 \simeq 0.19$ (well below the $5\%$ critical value $G_{8}^{-1}(0.95) \approx 15.5073$).

**Note.** Section 9.9 Wald Tests. Source passage: Ch_09/Ch_09.md, lines 279-279; manuscript p. 230.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (9.9 union wage restrictions)

**Depends on:** Definition (9.9 Wald statistic), Definition (9.9 F version of Wald statistic), Theorem 9.2, Example (Section 4.19 Empirical Example)

**Statement.**
To illustrate, consider the empirical results presented in Table 4.1. The hypothesis "Union membership does not affect wages" is the joint restriction that both coefficients on "Male Union Member" and "Female Union Member" are zero. We calculate the Wald statistic for this joint hypothesis and find $W=23$ (or $F=12.5$ ) with a p-value of $p=0.000$. Thus we reject the null hypothesis in favor of the alternative that at least one of the coefficients is non-zero. This does not mean that both coefficients are non-zero, just that one of the two is non-zero. Therefore examining both the joint Wald statistic and the individual t-statistics is useful for interpretation.

**Note (printed slip).** The text reports W = 23 (or F = 12.5) for a hypothesis of two restrictions; since F = W/q with q = 2, W = 23 corresponds to F = 11.5 (and F = 12.5 to W = 25).

**Note (printed slip).** The text cites Table 4.1 for these results; the wage regression is Table 4.2 (Section 4.19).

**Note (addendum).** Mathematical completion: Writing $\mathbb{H}_{0} : \beta_{\mathrm{MU}} = 0 \wedge \beta_{\mathrm{FU}} = 0$ via the $k \times 2$ selector matrix $\boldsymbol{R} = [e_{\mathrm{MU}}, e_{\mathrm{FU}}]$ ($\operatorname{rank}(\boldsymbol{R}) = 2$), De Morgan's law gives $\mathbb{H}_{1} : \beta_{\mathrm{MU}} \neq 0 \vee \beta_{\mathrm{FU}} \neq 0$. Since $\chi_{2}^{2} \sim \operatorname{Exponential}(1/2)$ (`hansen_2022_probabilitystatistics :: Result (3.16 exponential special case of chi-square)`), $1 - G_{2}(w) = e^{-w/2}$ for $w \ge 0$, so $W = 23$ yields $p = e^{-11.5} \approx 1.01 \times 10^{-5}$ (and $W = 25$ corresponding to $F = 12.5$ yields $p = e^{-12.5} \approx 3.73 \times 10^{-6}$).

**Note.** The coefficients come from the wage regression of Table 4.2 (Section 4.19). Section 9.9 Wald Tests. Source passage: Ch_09/Ch_09.md, lines 291-291; manuscript p. 231.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (9.9 marital status restrictions)

**Depends on:** Definition (9.9 Wald statistic), Definition (9.9 F version of Wald statistic), Theorem 9.2, Example (Section 4.19 Empirical Example)

**Statement.**
As a second example from the same regression, take the hypothesis that married status has no effect on mean wages for women. This is the joint restriction that the coefficients on "Married Female" and "Formerly Married Female" are zero. The Wald statistic for this hypothesis is $W=6.4(F=3.2)$ with a p-value of 0.04. Such a p-value is typically called "marginally significant" in the sense that it is slightly smaller than 0.05.

**Note (addendum).** Mathematical completion: Using the exact $\chi_{2}^{2} = \operatorname{Exponential}(1/2)$ survival function $1 - G_{2}(w) = e^{-w/2}$ (`hansen_2022_probabilitystatistics :: Result (3.16 exponential special case of chi-square)`), $W = 6.4$ ($F = W/2 = 3.2$) has asymptotic p-value $p = e^{-3.2} \approx 0.04076 \simeq 0.04 < 0.05$ (just above the $5\%$ critical value $-2\log(0.05) \approx 5.9915$).

**Note.** The joint restriction uses the same wage regression, Table 4.2 (Section 4.19). Section 9.9 Wald Tests. Source passage: Ch_09/Ch_09.md, lines 293-293; manuscript p. 231.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (9.16 restricted-residual Wald statistic)

**Depends on:** Definition (9.9 Wald statistic), Definition (9.16 score statistic)

**Statement.**
More generally, score and score-like statistics can be constructed from first-order conditions evaluated at restricted parameter estimates. Also, when test statistics are constructed using covariance matrix estimators which are calculated using restricted parameter estimates (e.g. restricted residuals) then these are often described as score tests.

An example of the latter is the Wald-type statistic

$$
    W=\left(r(\widehat{\beta})-\theta_{0}\right)^{\prime}\left(\widehat{\boldsymbol{R}}^{\prime} \widetilde{\boldsymbol{V}}_{\widehat{\beta}} \widehat{\boldsymbol{R}}\right)^{-1}\left(r(\widehat{\beta})-\theta_{0}\right)
$$

where the covariance matrix estimate $\widetilde{\boldsymbol{V}}_{\widehat{\beta}}$ is calculated using the restricted residuals $\widetilde{e}_{i}=Y_{i}-X_{i}^{\prime} \widetilde{\beta}$. This may be a good choice when $\beta$ and $\theta$ are high-dimensional as in this context there may be worry that the estimator $\widehat{\boldsymbol{V}}_{\widehat{\beta}}$ is imprecise.

**Note (addendum).** Mathematical completion (proof of null $\chi_{q}^{2}$ validity and fixed-alternative consistency): Let $\widetilde{\beta}$ be a restricted estimator satisfying $\widetilde{\beta} \xrightarrow{p} \beta_{0}$ under $\mathbb{H}_{0} : r(\beta_{0}) = \theta_{0}$ (e.g. $\widetilde{\beta}_{\mathrm{cls}}$ or $\widetilde{\beta}_{\mathrm{emd}}$ under `Assumption 7.2`, `Assumption 7.3` with $r \in C^{1}$ near $\beta_{0}$, and `Assumption 7.4`), and let $\widetilde{\boldsymbol{V}}_{\widehat{\beta}} = n^{-1}\widetilde{\boldsymbol{V}}_{\beta}$ with $\widetilde{\boldsymbol{V}}_{\beta} := \widehat{\boldsymbol{Q}}_{XX}^{-1}(n^{-1}\sum_{i=1}^{n}X_{i}X_{i}^{\prime}\widetilde{e}_{i}^{2})\widehat{\boldsymbol{Q}}_{XX}^{-1}$. Writing $\widetilde{e}_{i} = e_{i} - X_{i}^{\prime}(\widetilde{\beta} - \beta_{0})$, Hölder's inequality (`Result (Hölder's Inequality B.31)`) and `Theorem 6.1` give $\frac{1}{n}\sum_{i=1}^{n}\Vert X_{i}\Vert^{2}\vert\widetilde{e}_{i}^{2} - e_{i}^{2}\vert \le 2(\frac{1}{n}\sum_{i=1}^{n}\Vert X_{i}\Vert^{3}\vert e_{i}\vert)\Vert\widetilde{\beta} - \beta_{0}\Vert + (\frac{1}{n}\sum_{i=1}^{n}\Vert X_{i}\Vert^{4})\Vert\widetilde{\beta} - \beta_{0}\Vert^{2} \xrightarrow{p} 0$, so $\widetilde{\boldsymbol{V}}_{\beta} \xrightarrow{p} \boldsymbol{V}_{\beta}$ under $\mathbb{H}_{0}$ (and likewise under Pitman local alternatives $\beta_{n} = \beta_{0} + n^{-1/2}d$), implying $W_{\mathrm{res}} = W + o_{p}(1) \xrightarrow{d} \chi_{q}^{2}$. Under a *fixed* alternative $\beta_{1} \notin B_{0}$ where $\widetilde{\beta} \xrightarrow{p} \beta^{*} \in B_{0}$ (`Result (8.13 probability limit under a misspecified restriction)`), $\widetilde{\boldsymbol{V}}_{\beta} \xrightarrow{p} \boldsymbol{V}_{\beta}^{*} := \boldsymbol{Q}_{XX}^{-1}\mathbb{E}[XX^{\prime}(e + X^{\prime}(\beta_{1} - \beta^{*}))^{2}]\boldsymbol{Q}_{XX}^{-1} \ge \boldsymbol{V}_{\beta}$, so provided $\widehat{\boldsymbol{R}}^{\prime}\boldsymbol{V}_{\beta}^{*}\widehat{\boldsymbol{R}}$ has positive definite limit $\boldsymbol{R}(\beta_{1})^{\prime}\boldsymbol{V}_{\beta}^{*}\boldsymbol{R}(\beta_{1}) > 0$, $W_{\mathrm{res}}/n \xrightarrow{p} (r(\beta_{1}) - \theta_{0})^{\prime}[\boldsymbol{R}(\beta_{1})^{\prime}\boldsymbol{V}_{\beta}^{*}\boldsymbol{R}(\beta_{1})]^{-1}(r(\beta_{1}) - \theta_{0}) > 0$ remains consistent against fixed alternatives (though with smaller non-local slope than $W$ because $\boldsymbol{V}_{\beta}^{*} \ge \boldsymbol{V}_{\beta}$).

**Note.** Section 9.16 Score Tests. Source passage: Ch_09/Ch_09.md, lines 606-614; manuscript p. 237.

---

### Example (9.17 powers of the mean)

**Depends on:** Definition (9.9 Wald statistic)

**Statement.**
While the $t$ and Wald tests work well when the hypothesis is a linear restriction on $\beta$, they can work quite poorly when the restrictions are nonlinear. This can be seen by a simple example introduced by Lafontaine and White (1986). Take the model $Y \sim \mathrm{~N}\left(\beta, \sigma^{2}\right)$ and consider the hypothesis $\mathbb{H}_{0}: \beta=1$. Let $\widehat{\beta}$ and $\widehat{\sigma}^{2}$ be the sample mean and variance of $Y$. The standard Wald statistic to test $\mathbb{H}_{0}$ is

$$
    W=n \frac{(\widehat{\beta}-1)^{2}}{\widehat{\sigma}^{2}} .
$$

Notice that $\mathbb{H}_{0}$ is equivalent to the hypothesis $\mathbb{H}_{0}(s): \beta^{s}=1$ for any positive integer $s$. Letting $r(\beta)=$ $\beta^{s}$, and noting $\boldsymbol{R}=s \beta^{s-1}$, we find that the Wald statistic to test $\mathbb{H}_{0}(s)$ is

$$
    W_{s}=n \frac{\left(\widehat{\beta}^{s}-1\right)^{2}}{\widehat{\sigma}^{2} s^{2} \widehat{\beta}^{2 s-2}} .
$$

While the hypothesis $\beta^{s}=1$ is unaffected by the choice of $s$, the statistic $W_{s}$ varies with $s$. This is an unfortunate feature of the Wald statistic.

To demonstrate this effect, we have plotted in Figure 9.2 the Wald statistic $W_{s}$ as a function of $s$, setting $n / \widehat{\sigma}^{2}=10$. The increasing line is for the case $\widehat{\beta}=0.8$. The decreasing line is for the case $\widehat{\beta}=1.6$. It is easy to see that in each case there are values of $s$ for which the test statistic is significant relative to asymptotic critical values, while there are other values of $s$ for which the test statistic is insignificant. This is distressing because the choice of $s$ is arbitrary and irrelevant to the actual hypothesis.

Our first-order asymptotic theory is not useful to help pick $s$, as $W_{s} \underset{d}{\longrightarrow} \chi_{1}^{2}$ under $\mathbb{H}_{0}$ for any $s$. This is a context where **Monte Carlo simulation** can be quite useful as a tool to study and compare the exact distributions of statistical procedures in finite samples. The method uses random simulation to create artificial datasets to which we apply the statistical tools of interest. This produces random draws from the statistic's sampling distribution. Through repetition, features of this distribution can be calculated.

In the present context of the Wald statistic, one feature of importance is the Type I error of the test using the asymptotic 5\% critical value 3.84 – the probability of a false rejection, $\mathbb{P}\left[W_{s}>3.84 \mid \beta=1\right]$. Given the simplicity of the model this probability depends only on $s, n$, and $\sigma^{2}$. In Table 9.2 we report the results of a Monte Carlo simulation where we vary these three parameters. The value of $s$ is varied from 1 to 10, $n$ is varied among 20, 100, and 500, and $\sigma$ is varied among 1 and 3. The table reports the simulation estimate of the Type I error probability from 50,000 random samples. Each row of the table corresponds to a different value of $s$ – and thus corresponds to a particular choice of test statistic. The second through seventh columns contain the Type I error probabilities for different combinations of $n$ and $\sigma$. These probabilities are calculated as the percentage of the 50,000 simulated Wald statistics $W_{s}$ which are larger than 3.84. The null hypothesis $\beta^{s}=1$ is true so these probabilities are Type I error.

To interpret the table remember that the ideal Type I error probability is 5\% (.05) with deviations indicating distortion. Type I error rates between 3\% and 8\% are considered reasonable. Error rates above 10\% are considered excessive. Rates above 20\% are unacceptable. When comparing statistical procedures we compare the rates row by row, looking for tests for which rejection rates are close to 5\% and rarely fall outside of the 3\%-8\% range. For this particular example the only test which meets this criterion is the conventional $W=W_{1}$ test. Any other $s$ leads to a test with unacceptable Type I error probabilities.

In Table 9.2 you can also see the impact of variation in sample size. In each case the Type I error probability improves towards 5\% as the sample size $n$ increases. There is, however, no magic choice of $n$ for which all tests perform uniformly well. Test performance deteriorates as $s$ increases which is not surprising given the dependence of $W_{s}$ on $s$ as shown in Figure 9.2.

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

**Note (addendum).** Mathematical completion (algebraic proof of Lafontaine and White (1986) divergence/vanishing as $s$ varies): Note first that on $\mathbb{R}$, $\mathbb{H}_{0}(s) : \beta^{s} = 1$ equals $\{\beta = 1\}$ for *odd* integers $s \ge 1$, whereas for *even* $s$ it equals $\{\beta \in \{-1, 1\}\}$ unless the parameter space is restricted to $\beta > 0$ (and $\widehat{\sigma}^{2} > 0$, $\widehat{\beta} \neq 0$ are needed for $W_{s}$ to be finite). For any realization with $\widehat{\beta} > 0$ and $\widehat{\sigma}^{2} > 0$, factor $W_{s} = \frac{n\widehat{\beta}^{2}}{\widehat{\sigma}^{2}}[g_{\widehat{\beta}}(s)]^{2}$ for continuous $s > 0$, where $g_{b}(s) := \frac{1 - b^{-s}}{s}$. Differentiating with respect to $s$ and setting $u := s\log b$ gives $g_{b}^{\prime}(s) = \frac{b^{-s}(s\log b + 1) - 1}{s^{2}} = \frac{e^{-u}(u + 1) - 1}{s^{2}} < 0$ for every $b \neq 1$ and $s > 0$ (since $e^{u} > 1 + u$ for all $u \neq 0$): (i) when $0 < \widehat{\beta} < 1$ ($u < 0$, e.g. $\widehat{\beta} = 0.8$ with $n/\widehat{\sigma}^{2} = 10$ in Figure 9.2), $g_{\widehat{\beta}}(s) < 0$ and $g_{\widehat{\beta}}^{\prime}(s) < 0$ imply $\vert g_{\widehat{\beta}}(s)\vert = \frac{\widehat{\beta}^{-s} - 1}{s}$ is **strictly increasing** in $s \in (0, \infty)$ with $\lim_{s \to +\infty} W_{s} = +\infty$ exponentially fast ($W_{1} = 0.40$ vs $W_{10} \approx 5.56 > 3.84$); (ii) when $\widehat{\beta} > 1$ ($u > 0$, e.g. $\widehat{\beta} = 1.6$ with $n/\widehat{\sigma}^{2} = 10$), $g_{\widehat{\beta}}(s) > 0$ and $g_{\widehat{\beta}}^{\prime}(s) < 0$ imply $W_{s}$ is **strictly decreasing** in $s \in (0, \infty)$ with $\lim_{s \to 0^{+}} W_{s} = \frac{n}{\widehat{\sigma}^{2}}(\widehat{\beta}\log\widehat{\beta})^{2}$ ($\approx 5.66 > 3.84$, $W_{1} = 3.60$) and $\lim_{s \to +\infty} W_{s} = 0$ ($W_{10} \approx 0.25$). Thus for *every* sample with $0 < \widehat{\beta} \neq 1$, continuous real exponents $s > 0$ sweep $W_{s}$ across $(0, \infty)$ on $(0, 1)$ (and integer $s \ge 1$ make $W_{s}$ arbitrarily large whenever $0 < \widehat{\beta} < 1$ and arbitrarily close to ${0}$ whenever $\widehat{\beta} > 1$); under $\beta = 1$, writing $\widehat{\beta} = 1 + \frac{\sigma}{\sqrt{n}}Z_{n}$ yields $\sqrt{W_{s}} = \vert Z_{n} - \frac{s - 1}{2}\frac{\sigma}{\sqrt{n}}Z_{n}^{2} + O_{p}(n^{-1})\vert$, whose quadratic downward bias on $Z_{n} < 0$ (amplified when $\widehat{\beta}$ nears ${0}$ so $\widehat{\beta}^{2s-2} \approx 0$) drives the severe finite-sample Type I error inflation in Table 9.2.

**Note.** Section 9.17 Problems with Tests of Nonlinear Hypotheses. Source passage: Ch_09/Ch_09.md, lines 618-645, 675-692; manuscript p. 238-240.

**Note (references).** (1) Lafontaine, Francine and Kenneth J. White (1986): “Obtaining any Wald statistic you want,” *Economics Letters*, 21, 35-40. · [DOI 10.1016/0165-1765(86)90117-5](https://doi.org/10.1016/0165-1765%2886%2990117-5)

---

### Example (9.17 ratio of coefficients)

**Depends on:** Definition (9.9 Wald statistic), Definition (9.2 absolute t-statistic)

**Statement.**
This point can be illustrated through an example based on Gregory and Veall (1985). Take the model

$$
    Y =\beta_{0}+X_{1} \beta_{1}+X_{2} \beta_{2}+e \tag{9.14}
$$

$$
    \mathbb{E}[X e] =0
$$

and the hypothesis $\mathbb{H}_{0}: \frac{\beta_{1}}{\beta_{2}}=\theta_{0}$ where $\theta_{0}$ is a known constant. Equivalently, define $\theta=\beta_{1} / \beta_{2}$ so the hypothesis can be stated as $\mathbb{H}_{0}: \theta=\theta_{0}$.

Let $\widehat{\beta}=\left(\widehat{\beta}_{0}, \widehat{\beta}_{1}, \widehat{\beta}_{2}\right)$ be the least squares estimator of (9.14), let $\widehat{\boldsymbol{V}}_{\widehat{\beta}}$ be an estimator of the covariance matrix for $\widehat{\beta}$ and set $\widehat{\theta}=\widehat{\beta}_{1} / \widehat{\beta}_{2}$. Define

$$
    \widehat{\boldsymbol{R}}_{1}=\left(\begin{array}{c}
    0 \cr
    \frac{1}{\widehat{\beta}_{2}} \cr
    -\frac{\widehat{\beta}_{1}}{\widehat{\beta}_{2}^{2}}
    \end{array}\right)
$$

so that the standard error for $\widehat{\theta}$ is $s(\widehat{\theta})=\left(\widehat{\boldsymbol{R}}_{1}^{\prime} \widehat{\boldsymbol{V}}_{\widehat{\beta}} \widehat{\boldsymbol{R}}_{1}\right)^{1 / 2}$. In this case a t-statistic for $\mathbb{H}_{0}$ is

$$
    T_{1}=\frac{\left(\frac{\widehat{\beta}_{1}}{\widehat{\beta}_{2}}-\theta_{0}\right)}{s(\widehat{\theta})} .
$$

An alternative statistic can be constructed through reformulating the null hypothesis as

$$
    \mathbb{H}_{0}: \beta_{1}-\theta_{0} \beta_{2}=0 .
$$

A t-statistic based on this formulation of the hypothesis is

$$
    T_{2}=\frac{\widehat{\beta}_{1}-\theta_{0} \widehat{\beta}_{2}}{\left(\boldsymbol{R}_{2}^{\prime} \widehat{\boldsymbol{V}}_{\widehat{\beta}} \boldsymbol{R}_{2}\right)^{1 / 2}}
$$

where

$$
    \boldsymbol{R}_{2}=\left(\begin{array}{c}
    0 \cr
    1 \cr
    -\theta_{0}
    \end{array}\right) .
$$

To compare $T_{1}$ and $T_{2}$ we perform another simple Monte Carlo simulation. We let $X_{1}$ and $X_{2}$ be mutually independent $\mathrm{N}(0,1)$ variables, $e$ be an independent $\mathrm{N}\left(0, \sigma^{2}\right)$ draw with $\sigma=3$, and normalize $\beta_{0}=0$ and $\beta_{1}=1$. This leaves $\beta_{2}$ as a free parameter along with sample size $n$. We vary $\beta_{2}$ among 0.1, 0.25, 0.50, 0.75, and 1.0 and $n$ among 100 and 500.

The one-sided Type I error probabilities $\mathbb{P}[T<-1.645]$ and $\mathbb{P}[T>1.645]$ are calculated from 50,000 simulated samples. The results are presented in Table 9.3. Ideally, the entries in the table should be 0.05. However, the rejection rates for the $T_{1}$ statistic diverge greatly from this value, especially for small values of $\beta_{2}$. The left tail probabilities $\mathbb{P}\left[T_{1}<-1.645\right]$ greatly exceed 5\%, while the right tail probabilities $\mathbb{P}\left[T_{1}>1.645\right]$ are close to zero in most cases. In contrast, the rejection rates for the $T_{2}$ statistic are invariant to the value of $\beta_{2}$ and equal 5\% for both sample sizes. The implication of Table 9.3 is that the two t-ratios have dramatically different sampling behavior.

Table 9.3: Type I Error Probability of Asymptotic 5\% t-tests

| $\beta_{2}$ | $n=100$ | &nbsp; | &nbsp; | &nbsp; | $n=500$ | &nbsp; | &nbsp; | &nbsp; |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| &nbsp; | $\mathbb{P}(T<-1.645)$ | &nbsp; | $\mathbb{P}(T>1.645)$ | &nbsp; | $\mathbb{P}(T<-1.645)$ | &nbsp; | $\mathbb{P}(T>1.645)$ | &nbsp; |
| &nbsp; | $T_{1}$ | $T_{2}$ | $T_{1}$ | $T_{2}$ | $T_{1}$ | $T_{2}$ | $T_{1}$ | $T_{2}$ |
| 0.10 | 0.47 | 0.05 | 0.00 | 0.05 | 0.28 | 0.05 | 0.00 | 0.05 |
| 0.25 | 0.27 | 0.05 | 0.00 | 0.05 | 0.16 | 0.05 | 0.00 | 0.05 |
| 0.50 | 0.14 | 0.05 | 0.00 | 0.05 | 0.12 | 0.05 | 0.00 | 0.05 |
| 0.75 | 0.03 | 0.05 | 0.00 | 0.05 | 0.08 | 0.05 | 0.01 | 0.05 |
| 1.00 | 0.00 | 0.05 | 0.00 | 0.05 | 0.03 | 0.05 | 0.03 | 0.05 |


Rejection frequencies from 50,000 simulated random samples.

**Note (addendum).** Mathematical completion (algebraic proof of the Table 9.3 tail asymmetry in Gregory and Veall (1985) and exact pivotality of $T_{2}$): First, $\mathbb{H}_{0} : \beta_{1}/\beta_{2} = \theta_{0}$ requires $\beta_{2} \neq 0$ (and $T_{1}$ requires $\widehat{\beta}_{2} \neq 0$), whereas $\beta_{1} - \theta_{0}\beta_{2} = 0$ is defined on all of $\mathbb{R}^{3}$. Second, in the normal Monte Carlo DGP ($\beta_{1} = 1, \beta_{2} > 0, \theta_{0} = 1/\beta_{2} > 0$, independent $X_{1}, X_{2} \sim \mathrm{N}(0, 1)$ and $e \sim \mathrm{N}(0, \sigma^{2})$ with $\sigma = 3$), conditional on $\boldsymbol{X}$ (`Theorem 5.8`), $T_{2}$ computed with the homoskedastic covariance estimator has an **exact** Student $t_{n-3}$ null distribution completely free of $(\beta_{1}, \beta_{2}, \sigma^{2})$, explaining why $\mathbb{P}[T_{2} < -1.645] = \mathbb{P}[T_{2} > 1.645] = \mathbb{P}[t_{n-3} > 1.645] \approx 0.0516$ ($n = 100$) and ${0.0503}$ ($n = 500$) across every row of Table 9.3! By contrast, using the diagonal population approximation $\widehat{\boldsymbol{V}}_{\widehat{\beta},(1,2)} \approx \tau^{2}\boldsymbol{I}_{2}$ ($\tau = \sigma/\sqrt{n} = 0.30$ at $n = 100$), $s(\widehat{\theta}) \approx \frac{\tau}{\widehat{\beta}_{2}^{2}}\sqrt{\widehat{\beta}_{1}^{2} + \widehat{\beta}_{2}^{2}}$ gives $T_{1} \approx \frac{\operatorname{sgn}(\widehat{\beta}_{2})(\widehat{\beta}_{1} - \theta_{0}\widehat{\beta}_{2})\vert\widehat{\beta}_{2}\vert}{\tau\sqrt{\widehat{\beta}_{1}^{2} + \widehat{\beta}_{2}^{2}}}$: on the high-probability event $\{\widehat{\beta}_{1} > 0\}$ ($\mathbb{P}[\widehat{\beta}_{1} > 0] \approx \Phi(1/0.30) = 0.9996$), $T_{1}$ can be positive *only* when $0 < \widehat{\beta}_{2} < \beta_{2}\widehat{\beta}_{1}$, where setting $u := \widehat{\beta}_{2}/\widehat{\beta}_{1} > 0$ yields the deterministic ceiling $T_{1} \approx \frac{\widehat{\beta}_{1}}{\tau}\frac{u(1 - \theta_{0}u)}{\sqrt{1 + u^{2}}} < \frac{\widehat{\beta}_{1}}{\tau}\max_{u > 0}[u(1 - \theta_{0}u)] = \frac{\beta_{2}\widehat{\beta}_{1}}{4\tau}$! At $\beta_{2} = 0.10, n = 100$ ($\tau = 0.30$), this upper bound is $\frac{\widehat{\beta}_{1}}{12}$, so $T_{1} > 1.645$ would require $\widehat{\beta}_{1} > 19.74$ ($> 62$ standard deviations above ${1}$), proving why $\mathbb{P}[T_{1} > 1.645] \approx 0.00$, whereas *both* $\{\widehat{\beta}_{2} > \beta_{2}\widehat{\beta}_{1}\}$ and the sign-flip event $\{\widehat{\beta}_{2} < 0 < \widehat{\beta}_{1}\}$ (probability $\approx \Phi(-0.10/0.30) \approx 0.37$, where $\widehat{\beta}_{1}/\widehat{\beta}_{2} < 0 < \theta_{0}$) push $T_{1}$ negative and inflate $\mathbb{P}[T_{1} < -1.645] \approx 0.47$ (Nelson and Savin (1990)).

**Note.** Section 9.17 Problems with Tests of Nonlinear Hypotheses. Source passage: Ch_09/Ch_09.md, lines 647-673, 694-718, 722-735; manuscript p. 239-241.

**Note (references).** (1) Gregory, Allan W. and Michael R. Veall (1985): “On formulating Wald tests of nonlinear restrictions,” *Econometrica*, 53, 1465-1468. · [DOI 10.2307/1913221](https://doi.org/10.2307/1913221) (2) Nelson, Forrest D. and N. E. Savin (1990): “The danger of extrapolating asymptotic local power,” *Econometrica*, 58, 977-981. · [DOI 10.2307/2938360](https://doi.org/10.2307/2938360)

---

### Example (9.18 simulated estimation errors)

**Depends on:** Procedure (9.18 Monte Carlo simulation)

**Statement.**
Suppose we are interested in the bias, mean-squared error (MSE), and/or variance of the distribution of $\widehat{\theta}-\theta$. We then set $T=\widehat{\theta}-\theta$, run the above experiment, and calculate

$$
    \begin{aligned}
    \widehat{\operatorname{bias}}[\widehat{\theta}] & =\frac{1}{B} \sum_{b=1}^{B} T_{b}=\frac{1}{B} \sum_{b=1}^{B} \widehat{\theta}_{b}-\theta \cr
    \widehat{\operatorname{mse}}[\widehat{\theta}] & =\frac{1}{B} \sum_{b=1}^{B}\left(T_{b}\right)^{2}=\frac{1}{B} \sum_{b=1}^{B}\left(\widehat{\theta}_{b}-\theta\right)^{2} \cr
    \widehat{\operatorname{var}}[\widehat{\theta}] & =\widehat{\operatorname{mse}}[\widehat{\theta}]-(\widehat{\operatorname{bias}}[\hat{\theta}])^{2}
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assuming $\mathbb{E}_{F}[\widehat{\theta}^{2}] < \infty$ so $\operatorname{bias}[\widehat{\theta}]$, $\operatorname{mse}[\widehat{\theta}]$, and $\operatorname{var}[\widehat{\theta}]$ are finite, i.i.d. replication draws $T_{1}, \dots, T_{B}$ give exact unbiasedness $\mathbb{E}[\widehat{\operatorname{bias}}[\widehat{\theta}]] = \operatorname{bias}[\widehat{\theta}]$ and $\mathbb{E}[\widehat{\operatorname{mse}}[\widehat{\theta}]] = \operatorname{mse}[\widehat{\theta}]$, whereas the plug-in variance $\widehat{\operatorname{var}}[\widehat{\theta}] = \frac{1}{B}\sum_{b=1}^{B}(\widehat{\theta}_{b} - \bar{\theta}_{B})^{2} \ge 0$ satisfies $\mathbb{E}[\widehat{\operatorname{var}}[\widehat{\theta}]] = \frac{B - 1}{B}\operatorname{var}[\widehat{\theta}]$ (`hansen_2022_probabilitystatistics :: Theorem 6.8`), so multiplying by $\frac{B}{B - 1}$ ($B \ge 2$) yields the unbiased variance estimator (`hansen_2022_probabilitystatistics :: Theorem 6.9`).

**Note.** Section 9.18 Monte Carlo Simulation. Source passage: Ch_09/Ch_09.md, lines 772-780; manuscript p. 242.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (9.18 simulated test size)

**Depends on:** Procedure (9.18 Monte Carlo simulation), Definition (9.2 absolute t-statistic), Definition (9.3 asymptotic size)

**Statement.**
Suppose we are interested in the Type I error associated with an asymptotic 5\% two-sided t-test. We would then set $T=\vert\widehat{\theta}-\theta\vert / s(\widehat{\theta})$ and calculate

$$
    \widehat{P}=\frac{1}{B} \sum_{b=1}^{B} \mathbb{1}\left\{T_{b} \geq 1.96\right\}, \tag{9.15}
$$

the percentage of the simulated t-ratios which exceed the asymptotic 5\% critical value.

**Note (addendum).** Mathematical completion: When the finite-sample distribution of $T$ under $F$ has no atom at ${1.96}$, $\mathbb{P}_{F}[T_{b} \ge 1.96] = \mathbb{P}_{F}[T_{b} > 1.96]$, and using ${1.96}$ in place of $\Phi^{-1}(0.975) \approx 1.959964$ changes the normal limit by only $-4.2 \times 10^{-6}$; if $T$ is discrete with positive mass at the critical value $c$, the indicator in (9.15) should use strict inequality $\mathbb{1}\{T_{b} > c\}$ to match `Definition (9.2 test statistic and critical value)`.

**Note.** Section 9.18 Monte Carlo Simulation. Source passage: Ch_09/Ch_09.md, lines 782-788; manuscript p. 242.

---

### Example (9.18 simulated quantiles)

**Depends on:** Procedure (9.18 Monte Carlo simulation)

**Statement.**
Suppose we are interested in the 5\% and 95\% quantile of $T=\widehat{\theta}$ or $T=(\widehat{\theta}-\theta) / s(\widehat{\theta})$. We then compute the 5\% and 95\% sample quantiles of the sample $\left\{T_{b}\right\}$. For details on quantile estimation see Section 11.13 of *Probability and Statistics for Economists*.

**Note (addendum).** Mathematical completion: By `hansen_2022_probabilitystatistics :: Theorem 11.9`, if the sampling CDF $G(\cdot, F)$ of $T_{b}$ is differentiable at the $\tau$-quantile $q(\tau)$ ($\tau \in (0, 1)$) with positive density $g(q(\tau)) := \frac{\partial}{\partial u}G(q(\tau), F) > 0$, then as $B \to \infty$ the simulated sample quantile satisfies $\sqrt{B}(\widehat{q}_{B}(\tau) - q(\tau)) \xrightarrow{d} \mathrm{N}(0, \frac{\tau(1 - \tau)}{g(q(\tau))^{2}})$ (and $\widehat{q}_{B}(\tau) \xrightarrow{p} [q(\tau), q^{+}(\tau)]$ for general $G(\cdot, F)$ by `hansen_2022_probabilitystatistics :: Theorem 11.8`), showing that extreme tail quantiles where $g(q(\tau))$ is small require much larger $B$ for comparable precision.

**Note.** For quantile estimation the text points to Section 11.13 of Probability and Statistics for Economists. Section 9.18 Monte Carlo Simulation. Source passage: Ch_09/Ch_09.md, lines 790-790; manuscript p. 242.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (9.18 rejection frequency standard errors)

**Depends on:** Result (9.18 precision of simulated rejection probabilities)

**Statement.**
For example, if we are assessing an asymptotic 5\% test, then we can set $s(\widehat{p})=\sqrt{(.05)(.95) / B} \simeq .22 / \sqrt{B}$. Hence, standard errors for $B=100,1000$, and 5000, are, respectively, $s(\widehat{p})=.022, .007$, and .003.

**Note (addendum).** Mathematical completion: Numerically, $\sqrt{(0.05)(0.95)} = \sqrt{0.0475} \approx 0.217945 \simeq 0.22$, giving exact standard errors $s(\widehat{p}) \approx 0.02179$ ($B = 100$), ${0.006892}$ ($B = 1000$), and ${0.003082}$ ($B = 5000$), which round to ${0.022}$, ${0.007}$, and ${0.003}$.

**Note.** Section 9.18 Monte Carlo Simulation. Source passage: Ch_09/Ch_09.md, lines 800-800; manuscript p. 242.

---

### Example (9.18 replicating simulated rejection rates)

**Depends on:** Result (9.18 precision of simulated rejection probabilities)

**Statement.**
For example suppose a paper investigates a statistical test and reports a simulated rejection probability of 0.07 based on a simulation with $B=100$ replications. Suppose you attempt to replicate this result and find a rejection probability of 0.03 (again using $B=100$ simulation replications). Should you conclude that you have failed in your attempt? Absolutely not! Under the hypothesis that both simulations are identical you have two independent estimates, $\widehat{p}_{1}=0.07$ and $\widehat{p}_{2}=0.03$, of a common probability $p$. The asymptotic (as $B \rightarrow \infty$ ) distribution of their difference is $\sqrt{B}\left(\widehat{p}_{1}-\widehat{p}_{2}\right) \xrightarrow[d]{ } \mathrm{N}(0,2 p(1-p))$, so a standard error for $\widehat{p}_{1}-\widehat{p}_{2}=0.04$ is $\widehat{s}=\sqrt{2 \bar{p}(1-\bar{p}) / B} \simeq 0.03$, using the estimate $\bar{p}=\left(\widehat{p}_{1}+\widehat{p}_{2}\right) / 2$. Since the t-ratio ${0.04} / 0.03=1.3$ is not statistically significant it is incorrect to reject the null hypothesis that the two simulations are identical. The difference between the results $\widehat{p}_{1}=0.07$ and $\widehat{p}_{2}=0.03$ is consistent with random variation.

What should be done? The first mistake was to copy the previous paper's choice of $B=100$. Instead, suppose you set $B=10,000$ and now obtain $\widehat{p}_{2}=0.04$. Then $\widehat{p}_{1}-\widehat{p}_{2}=0.03$ and a standard error is $\widehat{s}=$ $\sqrt{\bar{p}(1-\bar{p})(1 / 100+1 / 10000)} \simeq 0.02$. Still we cannot reject the hypothesis that the two simulations are different. Even though the estimates (0.07 and 0.04) appear to be quite different, the difficulty is that the original simulation used a very small number of replications $(B=100)$ so the reported estimate is quite imprecise. In this case it is appropriate to conclude that your results "replicate" the previous study as there is no statistical evidence to reject the hypothesis that they are equivalent.

**Note (printed slip).** The second paragraph says “Still we cannot reject the hypothesis that the two simulations are different”; the hypothesis under test is that they are identical (a common rejection probability), so read “identical”, as in the first comparison.

**Note (addendum).** Mathematical completion: For independent simulation counts $B_{1}\widehat{p}_{1} \sim \operatorname{Binomial}(B_{1}, p)$ and $B_{2}\widehat{p}_{2} \sim \operatorname{Binomial}(B_{2}, p)$ under $\mathbb{H}_{0} : p_{1} = p_{2} = p \in (0, 1)$, $\operatorname{var}[\widehat{p}_{1} - \widehat{p}_{2}] = p(1 - p)(B_{1}^{-1} + B_{2}^{-1})$: (i) when $B_{1} = B_{2} = B \to \infty$, independent application of `hansen_2022_probabilitystatistics :: Theorem 11.5` yields $\sqrt{B}(\widehat{p}_{1} - \widehat{p}_{2}) \xrightarrow{d} \mathrm{N}(0, 2p(1 - p))$ and $\bar{p} = (\widehat{p}_{1} + \widehat{p}_{2})/2 \xrightarrow{p} p$ (at $B = 100, \widehat{p}_{1} = 0.07, \widehat{p}_{2} = 0.03$: $\bar{p} = 0.05$, $\widehat{s} = \sqrt{0.095/100} \approx 0.03082$, $T \approx 0.04/0.03082 \approx 1.30$); (ii) under unequal replication sizes $B_{1} \neq B_{2}$ with $\min(B_{1}, B_{2}) \to \infty$, $(\widehat{p}_{1} - \widehat{p}_{2})/\sqrt{p(1 - p)(B_{1}^{-1} + B_{2}^{-1})} \xrightarrow{d} \mathrm{N}(0, 1)$, where note that if $B_{1} = 100$ is fixed while $B_{2} \to \infty$, $(\widehat{p}_{1} + \widehat{p}_{2})/2$ retains non-vanishing variance from $\widehat{p}_{1}$ (and normal approximation for $\widehat{p}_{1}$ remains finite-$B_{1}$), whereas the sample-size-weighted pooled estimator $\widetilde{p} := \frac{B_{1}\widehat{p}_{1} + B_{2}\widehat{p}_{2}}{B_{1} + B_{2}}$ (${\approx 0.0403}$ at $B_{1} = 100, B_{2} = 10{,}000$, giving $\widetilde{s} \approx 0.01977$ and $T \approx 1.52$, vs unweighted $\bar{p} = 0.055, \widehat{s} \approx 0.02291, T \approx 1.31$, or unpooled $\widehat{s}_{\mathrm{unp}} = \sqrt{\widehat{p}_{1}(1 - \widehat{p}_{1})/B_{1} + \widehat{p}_{2}(1 - \widehat{p}_{2})/B_{2}} \approx 0.02559, T \approx 1.17$) is consistent whenever $B_{1} + B_{2} \to \infty$.

**Note.** Section 9.18 Monte Carlo Simulation. Source passage: Ch_09/Ch_09.md, lines 803-805; manuscript p. 243.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (9.19 confidence set for a ratio)

**Depends on:** Definition (9.19 test statistic inversion), Result (9.19 coverage of an inverted test), Example (9.17 ratio of coefficients)

**Statement.**
Now suppose that the parameter of interest $\theta=r(\beta)$ is a nonlinear function of the coefficient vector $\beta$. In this case the standard confidence interval for $\theta$ is the set $\widehat{C}$ as in (9.16) where $\widehat{\theta}=r(\widehat{\beta})$ is the point estimator and $s(\widehat{\theta})=\sqrt{\widehat{\boldsymbol{R}}^{\prime} \widehat{\boldsymbol{V}}_{\widehat{\beta}} \widehat{\boldsymbol{R}}}$ is the delta method standard error. This confidence interval is inverting the t-test based on the nonlinear hypothesis $r(\beta)=\theta$. The trouble is that in Section 9.17 we learned that there is no unique t-statistic for tests of nonlinear hypotheses and that the choice of parameterization matters greatly.

For example, if $\theta=\beta_{1} / \beta_{2}$ then the coverage probability of the standard interval (9.16) is 1 minus the probability of the Type I error, which as shown in Table 8.2 can be far from the nominal 5\%.

In this example a good solution is the same as discussed in Section 9.17 - to rewrite the hypothesis as a linear restriction. The hypothesis $\theta=\beta_{1} / \beta_{2}$ is the same as $\theta \beta_{2}=\beta_{1}$. The t-statistic for this restriction is

$$
    T(\theta)=\frac{\widehat{\beta}_{1}-\widehat{\beta}_{2} \theta}{\left(\boldsymbol{R}^{\prime} \widehat{\boldsymbol{V}}_{\widehat{\beta}} \boldsymbol{R}\right)^{1 / 2}}
$$

where

$$
    \boldsymbol{R}=\binom{1}{-\theta}
$$

and $\widehat{\boldsymbol{V}}_{\widehat{\beta}}$ is the covariance matrix for ( $\widehat{\beta}_{1} \widehat{\beta}_{2}$ ). A 95\% confidence interval for $\theta=\beta_{1} / \beta_{2}$ is the set of values of $\theta$ such that $\vert T(\theta)\vert \leq 1.96$. Since $T(\theta)$ is a nonlinear function of $\theta$ one method to find the confidence set is grid search over $\theta$.

**Referenced equations:**

$$
    \widehat{C}=[\widehat{\theta}-1.96 \times s(\widehat{\theta}), \quad \widehat{\theta}+1.96 \times s(\widehat{\theta})]=\{\theta:\vert T(\theta)\vert \leq 1.96\} . \tag{9.16}
$$

**Note (printed slip).** The text says the Type I error of the ratio test is “shown in Table 8.2”; Chapter 8 has no such table, and the simulation results for β₁/β₂ = θ₀ are in Table 9.3 (Section 9.17).

**Note (addendum).** Mathematical completion (closed-form Fieller (1954) quadratic solution without grid search): Let $\widehat{\boldsymbol{V}}_{\widehat{\beta},(1,2)} = \bigl[\begin{smallmatrix} v_{11} & v_{12} \cr v_{12} & v_{22} \end{smallmatrix}\bigr] > 0$ ($\det\widehat{\boldsymbol{V}}_{\widehat{\beta},(1,2)} = v_{11}v_{22} - v_{12}^{2} > 0$) and $c > 0$ ($c = 1.96$). Squaring $\vert T(\theta)\vert \le c$ rewrites the inverted set $\widehat{C}_{\mathrm{F}} = \{\theta \in \mathbb{R} : (\widehat{\beta}_{1} - \widehat{\beta}_{2}\theta)^{2} \le c^{2}(v_{11} - 2v_{12}\theta + v_{22}\theta^{2})\} = \{\theta \in \mathbb{R} : A\theta^{2} - 2B\theta + C \le 0\}$ as a closed-form quadratic sublevel set with $A := \widehat{\beta}_{2}^{2} - c^{2}v_{22}$, $B := \widehat{\beta}_{1}\widehat{\beta}_{2} - c^{2}v_{12}$, $C := \widehat{\beta}_{1}^{2} - c^{2}v_{11}$, and reduced discriminant $\frac{\Delta}{4} := B^{2} - AC = c^{2}\det(\widehat{\boldsymbol{V}}_{\widehat{\beta},(1,2)})[W_{12}(0, 0) - c^{2}]$, where $W_{12}(0, 0) := (\widehat{\beta}_{1}, \widehat{\beta}_{2})\widehat{\boldsymbol{V}}_{\widehat{\beta},(1,2)}^{-1}(\widehat{\beta}_{1}, \widehat{\beta}_{2})^{\prime}$ is the joint ${2}$-df Wald statistic for $\beta_{1} = \beta_{2} = 0$: (1) if $\vert t_{2}\vert := \vert\widehat{\beta}_{2}\vert/\sqrt{v_{22}} > c$ ($A > 0$, i.e. $\beta_{2} = 0$ is rejected at level $\alpha$), then $W_{12}(0, 0) \ge t_{2}^{2} > c^{2}$ forces $\Delta > 0$ automatically, so $\widehat{C}_{\mathrm{F}} = [\frac{B - \sqrt{\Delta/4}}{A},\, \frac{B + \sqrt{\Delta/4}}{A}]$ is a **nonempty compact interval**; (2) if $\vert t_{2}\vert < c$ ($A < 0$, weak denominator) and $W_{12}(0, 0) > c^{2}$ ($\Delta > 0$), $\widehat{C}_{\mathrm{F}} = (-\infty, \frac{B + \sqrt{\Delta/4}}{A}] \cup [\frac{B - \sqrt{\Delta/4}}{A}, +\infty)$ is the **union of two disjoint unbounded rays**; (3) if $\vert t_{2}\vert < c$ and $W_{12}(0, 0) \le c^{2}$ (${\Delta \le 0}$), $\widehat{C}_{\mathrm{F}} = \mathbb{R}$ (with boundary $\vert t_{2}\vert = c$ yielding a half-line when $B \neq 0$ and $\mathbb{R}$ when $B = 0$; Fieller (1954); Dufour (1997, Theorem 3.1)). Note also that at $\beta_{2} = 0$ with $\beta_{1} \neq 0$, $T(\theta)$ is undefined for $\theta = \beta_{1}/\beta_{2}$, whereas for any fixed $\theta \in \mathbb{R}$ the linear-form test rejects $\beta_{1} = \theta\beta_{2}$ w.p.a. 1.

**Note.** Section 9.19 Confidence Intervals by Test Inversion. Source passage: Ch_09/Ch_09.md, lines 823-839; manuscript p. 243-244.

**Note (references).** (1) Dufour, Jean-Marie (1997): “Some impossibility theorems in econometrics with applications to structural and dynamic models,” *Econometrica*, 65, 1365-1387. · [DOI 10.2307/2171740](https://doi.org/10.2307/2171740) (2) Fieller, Edgar C. (1954): “Some problems in interval estimation,” *Journal of the Royal Statistical Society: Series B*, 16, 175-185. · [DOI 10.1111/j.2517-6161.1954.tb00159.x](https://doi.org/10.1111/j.2517-6161.1954.tb00159.x)

---

### Example (9.19 experience at peak wages)

**Depends on:** Example (9.19 confidence set for a ratio), Example (Section 4.19 Empirical Example)

**Statement.**
For example, in the wage equation

$$
    \log (\mathit{wage})=\beta_{1} \mathit{experience}+\beta_{2} \mathit{experience}{ }^{2} / 100+\cdots
$$

the highest expected wage occurs at $\mathit{experience}=-50 \beta_{1} / \beta_{2}$. From Table 4.1 we have the point estimate $\widehat{\theta}=29.8$ and we can calculate the standard error $s(\widehat{\theta})=0.022$ for a 95\% confidence interval [29.8, 29.9]. However, if we instead invert the linear form of the test we numerically find the interval [29.1, 30.6] which is much larger. From the evidence presented in Section 9.17 we know the first interval can be quite inaccurate and the second interval is greatly preferred.

**Note (printed slip).** The text takes the point estimate “From Table 4.1”; the wage regression with experience and its square is Table 4.2 (Section 4.19).

**Note (addendum).** Mathematical completion (concavity requirement and numerical audit of $s(\widehat{\theta})$): First, $x \mapsto \beta_{1}x + \beta_{2}x^{2}/100$ attains a unique global *maximum* (rather than minimum or flat line) at $\theta = -50\beta_{1}/\beta_{2}$ if and only if $\beta_{2} < 0$. Second, a mathematical check against Table 4.2 (`Example (Section 4.19 Empirical Example)`: $\widehat{\beta}_{1} = 0.034$, $\sqrt{v_{11}} = 0.001$, $\widehat{\beta}_{2} = -0.056$, $\sqrt{v_{22}} = 0.002$) reveals a numerical slip in the printed delta-method standard error $s(\widehat{\theta}) = 0.022$ (and $[29.8, 29.9]$): applying `Example (9.19 confidence set for a ratio)` to $\theta = -50\beta_{1}/\beta_{2}$ with $g := c^{2}v_{22}/\widehat{\beta}_{2}^{2} \approx 1.96^{2}(0.002/0.056)^{2} \approx 0.0049 \ll 1$ ($\vert t_{2}\vert \approx 28 \gg 1.96$) yields the exact Fieller half-width identity $\frac{U_{\mathrm{F}} - L_{\mathrm{F}}}{2} = \frac{c}{1 - g}\sqrt{s(\widehat{\theta})^{2} - g\frac{2500(v_{11}v_{22} - v_{12}^{2})}{\widehat{\beta}_{2}^{2}v_{22}}} \le \frac{c}{1 - g}\,s(\widehat{\theta}) \approx 1.970\,s(\widehat{\theta})$. Consequently, the inverted linear-form interval $[29.1, 30.6]$ (half-width ${\approx 0.75}$) mathematically implies $s(\widehat{\theta}) \ge 0.75/1.970 \approx 0.38$ (matching $\frac{50}{\vert\widehat{\beta}_{2}\vert}\sqrt{v_{11} - 2(\widehat{\beta}_{1}/\widehat{\beta}_{2})v_{12} + (\widehat{\beta}_{1}/\widehat{\beta}_{2})^{2}v_{22}} \approx 0.383$ under $\operatorname{corr}(\widehat{\beta}_{1}, \widehat{\beta}_{2}) \approx -0.96$, where $0.383 \times \vert\widehat{\beta}_{2}\vert \approx 0.0215 \simeq 0.022$ accounts for the missing $\vert\widehat{\beta}_{2}\vert^{-1}$ factor in ${0.022}$); when $\vert t_{2}\vert \approx 28$ is strongly identified ($g \approx 0.005$), the correctly computed delta-method interval $29.8 \pm 1.96(0.383) \approx [29.1, 30.6]$ and the Fieller interval nearly coincide, whereas Fieller's advantage becomes decisive when $\vert t_{2}\vert$ is moderate or small.

**Note.** Table 4.2 (Section 4.19) supplies the wage regression estimates. Section 9.19 Confidence Intervals by Test Inversion. Source passage: Ch_09/Ch_09.md, lines 841-847; manuscript p. 244.

---

### Example (9.20 two Bonferroni comparisons)

**Depends on:** Result (9.20 Bonferroni correction)

**Statement.**
To illustrate, suppose we have two coefficient estimates with individual p-values 0.04 and 0.15. Based on a conventional 5\% level the standard individual tests would suggest that the first coefficient estimate is "significant" but not the second. A Bonferroni 5\% test, however, does not reject as it would require that the smallest p-value be smaller than 0.025, which is not the case in this example. Alternatively, the Bonferroni familywise p-value is $0.04 \times 2=0.08$, which is not significant at the $5 \%$ level.

In contrast, if the two p-values were 0.01 and 0.15, then the Bonferroni familywise p-value would be $0.01 \times 2=0.02$, which is significant at the $5 \%$ level.

**Note (addendum).** Mathematical completion: Comparing with Holm's step-down procedure (`Result (9.20 Bonferroni correction)`, Holm (1979, Theorem 1)): at $k = 2$ and $\alpha = 0.05$, the global rejection event $\{p_{(1)} < 0.025\}$ is identical for Bonferroni and Holm (so neither rejects for $(0.04, 0.15)$ and both reject $\mathbb{H}_{1}$ for $(0.01, 0.15)$), while if the second p-value were ${0.04}$ alongside ${0.01}$, Holm would reject *both* hypotheses (${0.01} < 0.025$ and ${0.04} < 0.05$) with strong FWER ${\le 0.05}$, whereas Bonferroni would reject only the first.

**Note.** Section 9.20 Multiple Tests and Bonferroni Corrections. Source passage: Ch_09/Ch_09.md, lines 877-879; manuscript p. 245.

**Note (references).** (1) Holm, Sture (1979): “A simple sequentially rejective multiple test procedure,” *Scandinavian Journal of Statistics*, 6, 65-70. · [JSTOR: 4615733](https://www.jstor.org/stable/4615733)

---

### Example (9.21 power against a positive mean)

**Depends on:** Definition (9.5 Type II error and power)

**Statement.**
The **power** of a test is the probability of rejecting $\mathbb{H}_{0}$ when $\mathbb{H}_{1}$ is true.

For simplicity suppose that $Y_{i}$ is i.i.d. $\mathrm{N}\left(\theta, \sigma^{2}\right)$ with $\sigma^{2}$ known, consider the t-statistic $T(\theta)=\sqrt{n}(\bar{Y}-\theta) / \sigma$, and tests of $\mathbb{H}_{0}: \theta=0$ against $\mathbb{H}_{1}: \theta>0$. We reject $\mathbb{H}_{0}$ if $T=T(0)>c$. Note that

$$
    T=T(\theta)+\sqrt{n} \theta / \sigma
$$

and $T(\theta)$ has an exact $\mathrm{N}(0,1)$ distribution. This is because $T(\theta)$ is centered at the true mean $\theta$, while the test statistic $T(0)$ is centered at the (false) hypothesized mean of 0.

The power of the test is

$$
    \mathbb{P}[T>c \mid \theta]=\mathbb{P}[\mathrm{Z}+\sqrt{n} \theta / \sigma>c]=1-\Phi(c-\sqrt{n} \theta / \sigma) .
$$

This function is monotonically increasing in $\mu$ and $n$, and decreasing in $\sigma$ and $c$.

Notice that for any $c$ and ${\theta \neq 0}$ the power increases to 1 as $n \rightarrow \infty$. This means that for $\theta \in \mathbb{H}_{1}$ the test will reject $\mathbb{H}_{0}$ with probability approaching 1 as the sample size gets large. We call this property **test consistency**.

**Note (printed slip).** After the power formula the text says the function is “monotonically increasing in μ and n”; no μ appears in this example and the mean is θ, so read “increasing in θ and n”.

**Note (printed slip).** The text says “for any c and θ ≠ 0 the power increases to 1 as n → ∞”; for this one-sided test (reject when T > c) that holds only for θ > 0, the alternative ℍ₁, while for θ < 0 the power 1 − Φ(c − √n θ/σ) tends to 0.

**Note (addendum).** Mathematical completion: Assuming $\sigma > 0$, for $Y_{1}, \dots, Y_{n} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(\theta, \sigma^{2})$ the family has strict monotone likelihood ratio in $\bar{Y}$, so by the Neyman–Pearson Lemma (`hansen_2022_probabilitystatistics :: Theorem 13.5`, `hansen_2022_probabilitystatistics :: Result (13.11 most powerful normal mean test)`) the test $\{T(0) > \Phi^{-1}(1 - \alpha)\}$ is the **exact finite-sample uniformly most powerful (UMP)** level-$\alpha$ test of $\mathbb{H}_{0} : \theta \le 0$ against $\mathbb{H}_{1} : \theta > 0$, with partial derivatives $\frac{\partial\pi}{\partial\theta} = \frac{\sqrt{n}}{\sigma}\phi(c - \frac{\sqrt{n}\theta}{\sigma}) > 0$ for all $\theta \in \mathbb{R}$, $\frac{\partial\pi}{\partial n} = \frac{\theta}{2\sqrt{n}\sigma}\phi(c - \frac{\sqrt{n}\theta}{\sigma})$ (strictly positive iff $\theta > 0$, strictly negative when $\theta < 0$), and $\frac{\partial\pi}{\partial\sigma} = -\frac{\sqrt{n}\theta}{\sigma^{2}}\phi(c - \frac{\sqrt{n}\theta}{\sigma})$ (strictly negative iff $\theta > 0$).

**Note.** Section 9.21 Power and Test Consistency. Source passage: Ch_09/Ch_09.md, lines 883-901; manuscript p. 245.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (9.22 one-sided power curves)

**Depends on:** Definition (9.22 asymptotic local power)

**Statement.**
In Figure 9.3(a) we plot the local power function $\pi(\delta)$ as a function of $\delta \in[-1,4]$ for tests of asymptotic size $\alpha=0.05$ and $\alpha=0.01$. $\delta=0$ corresponds to the null hypothesis so $\pi(\delta)=\alpha$. The power functions are monotonically increasing in $\delta$. Note that the power is lower than $\alpha$ for $\delta<0$ due to the one-sided nature of the test.

We can see that the power functions are ranked by $\alpha$ so that the test with $\alpha=0.05$ has higher power than the test with $\alpha=0.01$. This is the inherent trade-off between size and power. Decreasing size induces a decrease in power, and conversely.

*[Figure 9.3: image not reproduced; see manuscript p. 248.]*
(a) One-Sided t Test  (b) Vector Case
Figure 9.3: Asymptotic Local Power Function

**Note (printed slip).** In Figure 9.3(a) the lower power curve is labelled α = 0.1; it is the curve for α = 0.01 (the text plots sizes 0.05 and 0.01 and puts 50% power for the 1% test at δ = 2.33), since a test of size 0.1 would have higher power than the 5% test.

**Note (addendum).** Mathematical completion: For any $0 < \alpha_{1} < \alpha_{2} < 1$, strict monotonicity of $\Phi^{-1}$ on $(0, 1)$ gives $c(\alpha_{1}) = \Phi^{-1}(1 - \alpha_{1}) > \Phi^{-1}(1 - \alpha_{2}) = c(\alpha_{2})$ (${2.32635} > 1.64485$ for $\alpha_{1} = 0.01 < \alpha_{2} = 0.05$), so strict monotonicity of $\Phi$ on $\mathbb{R}$ implies $\pi_{\alpha_{1}}(\delta) = \Phi(\delta - c(\alpha_{1})) < \Phi(\delta - c(\alpha_{2})) = \pi_{\alpha_{2}}(\delta)$ for every $\delta \in \mathbb{R}$.

**Note.** Section 9.22 Asymptotic Local Power. Source passage: Ch_09/Ch_09.md, lines 979-985; manuscript p. 247-248.

---

### Example (9.22 married female wage premium)

**Depends on:** Definition (9.22 asymptotic local power), Result (9.22 standardized local departure), Example (Section 4.19 Empirical Example)

**Statement.**
For example, from Table 4.2 the standard error for the coefficient on "Married Female" is 0.010. Thus, in this example $\delta=1$ corresponds to $\theta_{n}=0.010$ or an 1.0\% wage premium for married females. Our calculations show that the asymptotic power of a one-sided 5\% test against this alternative is about 26\%.

**Note (addendum).** Mathematical completion: At $\delta = 1$ ($\theta_{n} = 0.010$, one standard error above ${0}$), the one-sided $5\%$ asymptotic local power is $\Phi(1 - \Phi^{-1}(0.95)) \approx \Phi(-0.64485) \approx 0.25951 \simeq 26\%$, whereas the two-sided $5\%$ asymptotic local power from `Theorem 9.10` is even smaller: $\Phi(1 - \Phi^{-1}(0.975)) + \Phi(-1 - \Phi^{-1}(0.975)) \approx 0.1685 + 0.0015 = 17.0\%$.

**Note.** The standard error for the Married Female coefficient comes from Table 4.2. Section 9.22 Asymptotic Local Power. Source passage: Ch_09/Ch_09.md, lines 995-995; manuscript p. 248.

---

### Example (9.22 sample size for equal power)

**Depends on:** Definition (9.22 asymptotic local power), Result (9.22 standardized local departure)

**Statement.**
The difference between power functions can be measured either vertically or horizontally. For example, in Figure 9.3(a) there is a vertical dashed line at $\delta=1$, showing that the asymptotic local power function $\pi(\delta)$ equals 26\% for $\alpha=0.0$, and 9\% for $\alpha=0.01$. This is the difference in power across tests of differing size, holding fixed the parameter in the alternative.

A horizontal comparison can also be illuminating. To illustrate, in Figure 9.3(a) there is a horizontal dashed line at 50\% power. 50\% power is a useful benchmark as it is the point where the test has equal odds of rejection and acceptance. The dotted line crosses the two power curves at $\delta=1.65(\alpha=0.05)$ and $\delta=2.33(\alpha=0.01)$. This means that the parameter $\theta$ must be at least 1.65 standard errors above the hypothesized value for a one-sided 5\% test to have 50\% (approximate) power, and 2.33 standard errors for a one-sided 1\% test.

The ratio of these values (e.g. ${2.33} / 1.65=1.41$ ) measures the relative parameter magnitude needed to achieve the same power. (Thus, for a 1\% size test to achieve 50\% power, the parameter must be 41\% larger than for a 5\% size test.) Even more interesting, the square of this ratio (e.g. $1.41^{2}=2$ ) is the increase in sample size needed to achieve the same power under fixed parameters. That is, to achieve 50\% power, a 1\% size test needs twice as many observations as a 5\% size test. This interpretation follows by the following informal argument. By definition and (9.17) $\delta=h / \sqrt{V_{\theta}}=\sqrt{n}\left(\theta_{n}-\theta_{0}\right) / \sqrt{V_{\theta}}$. Thus holding $\theta$ and $V_{\theta}$ fixed, $\delta^{2}$ is proportional to $n$.

**Referenced equations:**

$$
    \theta_{n}=r\left(\beta_{n}\right)=\theta_{0}+n^{-1 / 2} h \tag{9.17}
$$

**Note (printed slip).** The text says the local power at δ = 1 “equals 26% for α = 0.0”; read α = 0.05, the 5% test of the preceding paragraph.

**Note (addendum).** Mathematical completion: More generally, for any target local power $\pi^{*} \in (\alpha, 1)$, inverting $\Phi(\delta - \Phi^{-1}(1 - \alpha)) = \pi^{*}$ gives the required standardized departure $\delta(\alpha, \pi^{*}) = \Phi^{-1}(1 - \alpha) + \Phi^{-1}(\pi^{*})$ and approximate sample size $n(\alpha, \pi^{*}) = \frac{V_{\theta}}{(\theta - \theta_{0})^{2}}[\Phi^{-1}(1 - \alpha) + \Phi^{-1}(\pi^{*})]^{2}$; at $\pi^{*} = 0.50$ ($\Phi^{-1}(0.50) = 0$), $\delta(0.05, 0.50) = \Phi^{-1}(0.95) \approx 1.64485 \simeq 1.65$ and $\delta(0.01, 0.50) = \Phi^{-1}(0.99) \approx 2.32635 \simeq 2.33$ (with $\pi_{0.01}(1) = \Phi(1 - 2.32635) \approx 0.0924 \simeq 9\%$), giving ratio $2.32635/1.64485 \approx 1.41432 \simeq 1.41$ and sample-size factor $(1.41432)^{2} \approx 2.0003 \simeq 2$.

**Note.** Section 9.22 Asymptotic Local Power. Source passage: Ch_09/Ch_09.md, lines 997-1001; manuscript p. 248-249.

---

### Example (9.23 dimension and local power)

**Depends on:** Theorem 9.11

**Statement.**
Figure 9.3(b) plots $\pi(\lambda)$ as a function of $\lambda$ for $q=1, q=2$, and $q=3$, and $\alpha=0.05$. The asymptotic power functions are monotonically increasing in $\lambda$ and asymptote to one.

Figure 9.3(b) also shows the power loss for fixed non-centrality parameter $\lambda$ as the dimensionality of the test increases. The power curves shift to the right as $q$ increases, resulting in a decrease in power. This is illustrated by the dashed line at 50\% power. The dashed line crosses the three power curves at $\lambda=3.85(q=1), \lambda=4.96(q=2)$, and $\lambda=5.77(q=3)$. The ratio of these $\lambda$ values correspond to the relative sample sizes needed to obtain the same power. Thus increasing the dimension of the test from $q=1$ to $q=2$ requires a 28\% increase in sample size, or an increase from $q=1$ to $q=3$ requires a 50\% increase in sample size, to maintain 50\% power.

**Note (addendum).** Mathematical completion: The strict rightward shift of the power curves as $q$ increases for fixed $\lambda > 0$ and $\alpha \in (0, 1)$ is a general theorem of Das Gupta and Perlman (1974, Theorem 2.1): $\pi_{q}(\lambda) = \mathbb{P}[\chi_{q}^{2}(\lambda) > G_{q}^{-1}(1 - \alpha)]$ is **strictly decreasing** in $q \ge 1$ for every $\lambda > 0$ and $\alpha \in (0, 1)$ (in particular, adding $q - q_{1}$ true nuisance restrictions with orthogonal estimator errors leaves $\lambda = h^{\prime}\boldsymbol{V}_{\theta}^{-1}h$ unchanged while increasing degrees of freedom from $q_{1}$ to $q$, strictly reducing local power). Numerically, solving $\mathbb{P}[\chi_{q}^{2}(\lambda_{q}) > G_{q}^{-1}(0.95)] = 0.50$ yields $\lambda_{1} \approx 3.8415$ (printed ${3.85}$), $\lambda_{2} \approx 4.9570 \simeq 4.96$, and $\lambda_{3} \approx 5.7662 \simeq 5.77$, with exact ratios $\lambda_{2}/\lambda_{1} \approx 1.290$ ($4.96/3.85 \approx 1.288$, roughly $28\%$–$29\%$) and $\lambda_{3}/\lambda_{1} \approx 1.501 \simeq 1.50$ ($50\%$ sample-size increase, since $\lambda = n(\theta_{n} - \theta_{0})^{\prime}\boldsymbol{V}_{\theta}^{-1}(\theta_{n} - \theta_{0})$ scales linearly with $n$ for fixed $(\theta_{n} - \theta_{0}, \boldsymbol{V}_{\theta})$).

**Note.** Section 9.23 Asymptotic Local Power, Vector Case. Source passage: Ch_09/Ch_09.md, lines 1071-1073; manuscript p. 250.

**Note (references).** (1) Das Gupta, Somesh and Michael D. Perlman (1974): “Power of the noncentral F-test: Effect of additional variates on Hotelling's T²-test,” *Journal of the American Statistical Association*, 69, 174-180. · [DOI 10.1080/01621459.1974.10480147](https://doi.org/10.1080/01621459.1974.10480147)
