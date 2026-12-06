[Econometrics: records](../README.md) / [`examples_ch09`](../examples_ch09.md) / part 2 of 2

### Example (9.18 simulated estimation errors)

**Depends on:** Procedure (9.18 Monte Carlo simulation)

**Statement.**
Suppose we are interested in the bias, mean-squared error (MSE), and/or variance of the distribution of $\widehat{\theta}-\theta$. We then set $T=\widehat{\theta}-\theta$, run the above experiment, and calculate

$$
    \begin{aligned}
    \widehat{\mathop{\mathrm{bias}}\nolimits}[\widehat{\theta}] & =\frac{1}{B} \sum _ {b=1}^{B} T _ {b}=\frac{1}{B} \sum _ {b=1}^{B} \widehat{\theta} _ {b}-\theta \cr
    \widehat{\mathop{\mathrm{mse}}\nolimits}[\widehat{\theta}] & =\frac{1}{B} \sum _ {b=1}^{B}\left(T _ {b}\right)^{2}=\frac{1}{B} \sum _ {b=1}^{B}\left(\widehat{\theta} _ {b}-\theta\right)^{2} \cr
    \widehat{\mathop{\mathrm{var}}\nolimits}[\widehat{\theta}] & =\widehat{\mathop{\mathrm{mse}}\nolimits}[\widehat{\theta}]-(\widehat{\mathop{\mathrm{bias}}\nolimits}[\hat{\theta}])^{2}
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Assuming $𝔼 _ {F}[\widehat{\theta}^{2}] \lt \infty$ so $\mathop{\mathrm{bias}}\nolimits[\widehat{\theta}]$, $\mathop{\mathrm{mse}}\nolimits[\widehat{\theta}]$, and $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]$ are finite, i.i.d. replication draws $T _ {1}, \dots, T _ {B}$ give exact unbiasedness $𝔼[\widehat{\mathop{\mathrm{bias}}\nolimits}[\widehat{\theta}]] = \mathop{\mathrm{bias}}\nolimits[\widehat{\theta}]$ and $𝔼[\widehat{\mathop{\mathrm{mse}}\nolimits}[\widehat{\theta}]] = \mathop{\mathrm{mse}}\nolimits[\widehat{\theta}]$, whereas the plug-in variance $\widehat{\mathop{\mathrm{var}}\nolimits}[\widehat{\theta}] = \frac{1}{B}\sum _ {b=1}^{B}(\widehat{\theta} _ {b} - \bar{\theta} _ {B})^{2} \ge 0$ satisfies $𝔼[\widehat{\mathop{\mathrm{var}}\nolimits}[\widehat{\theta}]] = \frac{B - 1}{B}\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]$ (`hansen_2022_probabilitystatistics :: Theorem 6.8`), so multiplying by $\frac{B}{B - 1}$ ($B \ge 2$) yields the unbiased variance estimator (`hansen_2022_probabilitystatistics :: Theorem 6.9`).

**Note.** Section 9.18 Monte Carlo Simulation. Source passage: Ch_09/Ch_09.md, lines 772-780; manuscript p. 242.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (9.18 simulated test size)

**Depends on:** Procedure (9.18 Monte Carlo simulation), Definition (9.2 absolute t-statistic), Definition (9.3 asymptotic size)

**Statement.**
Suppose we are interested in the Type I error associated with an asymptotic 5\% two-sided t-test. We would then set $T=\vert\widehat{\theta}-\theta\vert / s(\widehat{\theta})$ and calculate

$$
    \widehat{P}=\frac{1}{B} \sum _ {b=1}^{B} \mathbb{1}\left\lbrace T _ {b} \geq 1.96\right\rbrace, \qquad (9.15)
$$

the percentage of the simulated t-ratios which exceed the asymptotic 5\% critical value.

**Note (addendum).** Mathematical completion: When the finite-sample distribution of $T$ under $F$ has no atom at ${1.96}$, $ℙ _ {F}[T _ {b} \ge 1.96] = ℙ _ {F}[T _ {b} \gt 1.96]$, and using ${1.96}$ in place of $\Phi^{-1}(0.975) \approx 1.959964$ changes the normal limit by only $-4.2 \times 10^{-6}$; if $T$ is discrete with positive mass at the critical value $c$, the indicator in (9.15) should use strict inequality $\mathbb{1}\lbrace T _ {b} \gt c\rbrace$ to match `Definition (9.2 test statistic and critical value)`.

**Note.** Section 9.18 Monte Carlo Simulation. Source passage: Ch_09/Ch_09.md, lines 782-788; manuscript p. 242.

---

### Example (9.18 simulated quantiles)

**Depends on:** Procedure (9.18 Monte Carlo simulation)

**Statement.**
Suppose we are interested in the 5\% and 95\% quantile of $T=\widehat{\theta}$ or $T=(\widehat{\theta}-\theta) / s(\widehat{\theta})$. We then compute the 5\% and 95\% sample quantiles of the sample $\left\lbrace T _ {b}\right\rbrace$. For details on quantile estimation see Section 11.13 of *Probability and Statistics for Economists*.

**Note (addendum).** Mathematical completion: By `hansen_2022_probabilitystatistics :: Theorem 11.9`, if the sampling CDF $G(\cdot, F)$ of $T _ {b}$ is differentiable at the $\tau$-quantile $q(\tau)$ ($\tau \in (0, 1){}$) with positive density $g(q(\tau)) := \frac{\partial}{\partial u}G(q(\tau), F) \gt 0$, then as $B \to \infty$ the simulated sample quantile satisfies $\sqrt{B}(\widehat{q} _ {B}(\tau) - q(\tau)) \xrightarrow{d} \mathrm{N}(0, \frac{\tau(1 - \tau)}{g(q(\tau))^{2}})$ (and $\widehat{q} _ {B}(\tau) \xrightarrow{p} [q(\tau), q^{+}(\tau)]$ for general $G(\cdot, F)$ by `hansen_2022_probabilitystatistics :: Theorem 11.8`), showing that extreme tail quantiles where $g(q(\tau))$ is small require much larger $B$ for comparable precision.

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
For example suppose a paper investigates a statistical test and reports a simulated rejection probability of 0.07 based on a simulation with $B=100$ replications. Suppose you attempt to replicate this result and find a rejection probability of 0.03 (again using $B=100$ simulation replications). Should you conclude that you have failed in your attempt? Absolutely not! Under the hypothesis that both simulations are identical you have two independent estimates, $\widehat{p} _ {1}=0.07$ and $\widehat{p} _ {2}=0.03$, of a common probability $p$. The asymptotic (as $B \rightarrow \infty$ ) distribution of their difference is $\sqrt{B}\left(\widehat{p} _ {1}-\widehat{p} _ {2}\right) \xrightarrow[d]{ } \mathrm{N}(0,2 p(1-p))$, so a standard error for $\widehat{p} _ {1}-\widehat{p} _ {2}=0.04$ is $\widehat{s}=\sqrt{2 \bar{p}(1-\bar{p}) / B} \simeq 0.03$, using the estimate $\bar{p}=\left(\widehat{p} _ {1}+\widehat{p} _ {2}\right) / 2$. Since the t-ratio ${0.04} / 0.03=1.3$ is not statistically significant it is incorrect to reject the null hypothesis that the two simulations are identical. The difference between the results $\widehat{p} _ {1}=0.07$ and $\widehat{p} _ {2}=0.03$ is consistent with random variation.

What should be done? The first mistake was to copy the previous paper's choice of $B=100$. Instead, suppose you set $B=10,000$ and now obtain $\widehat{p} _ {2}=0.04$. Then $\widehat{p} _ {1}-\widehat{p} _ {2}=0.03$ and a standard error is $\widehat{s}=$ $\sqrt{\bar{p}(1-\bar{p})(1 / 100+1 / 10000)} \simeq 0.02$. Still we cannot reject the hypothesis that the two simulations are different. Even though the estimates (0.07 and 0.04) appear to be quite different, the difficulty is that the original simulation used a very small number of replications $(B=100)$ so the reported estimate is quite imprecise. In this case it is appropriate to conclude that your results "replicate" the previous study as there is no statistical evidence to reject the hypothesis that they are equivalent.

**Note (printed slip).** The second paragraph says “Still we cannot reject the hypothesis that the two simulations are different”; the hypothesis under test is that they are identical (a common rejection probability), so read “identical”, as in the first comparison.

**Note (addendum).** Mathematical completion: For independent simulation counts $B _ {1}\widehat{p} _ {1} \sim \mathop{\mathrm{Binomial}}\nolimits(B _ {1}, p)$ and $B _ {2}\widehat{p} _ {2} \sim \mathop{\mathrm{Binomial}}\nolimits(B _ {2}, p)$ under $ℍ _ {0} : p _ {1} = p _ {2} = p \in (0, 1)$, $\mathop{\mathrm{var}}\nolimits[\widehat{p} _ {1} - \widehat{p} _ {2}] = p(1 - p)(B _ {1}^{-1} + B _ {2}^{-1})$: (i) when $B _ {1} = B _ {2} = B \to \infty$, independent application of `hansen_2022_probabilitystatistics :: Theorem 11.5` yields $\sqrt{B}(\widehat{p} _ {1} - \widehat{p} _ {2}) \xrightarrow{d} \mathrm{N}(0, 2p(1 - p))$ and $\bar{p} = (\widehat{p} _ {1} + \widehat{p} _ {2})/2 \xrightarrow{p} p$ (at $B = 100, \widehat{p} _ {1} = 0.07, \widehat{p} _ {2} = 0.03$: $\bar{p} = 0.05$, $\widehat{s} = \sqrt{0.095/100} \approx 0.03082$, $T \approx 0.04/0.03082 \approx 1.30$); (ii) under unequal replication sizes $B _ {1} \neq B _ {2}$ with $\min(B _ {1}, B _ {2}) \to \infty$, $(\widehat{p} _ {1} - \widehat{p} _ {2})/\sqrt{p(1 - p)(B _ {1}^{-1} + B _ {2}^{-1})} \xrightarrow{d} \mathrm{N}(0, 1)$, where note that if $B _ {1} = 100$ is fixed while $B _ {2} \to \infty$, $(\widehat{p} _ {1} + \widehat{p} _ {2})/2$ retains non-vanishing variance from $\widehat{p} _ {1}$ (and normal approximation for $\widehat{p} _ {1}$ remains $\text{finite-}B _ {1}$), whereas the sample-size-weighted pooled estimator $\widetilde{p} := \frac{B _ {1}\widehat{p} _ {1} + B _ {2}\widehat{p} _ {2}}{B _ {1} + B _ {2}}$ (${\approx 0.0403}$ at $B _ {1} = 100, B _ {2} = 10{,}000$, giving $\widetilde{s} \approx 0.01977$ and $T \approx 1.52$, vs unweighted $\bar{p} = 0.055, \widehat{s} \approx 0.02291, T \approx 1.31$, or unpooled $\widehat{s} _ {\mathrm{unp}} = \sqrt{\widehat{p} _ {1}(1 - \widehat{p} _ {1})/B _ {1} + \widehat{p} _ {2}(1 - \widehat{p} _ {2})/B _ {2}} \approx 0.02559, T \approx 1.17$) is consistent whenever $B _ {1} + B _ {2} \to \infty$.

**Note.** Section 9.18 Monte Carlo Simulation. Source passage: Ch_09/Ch_09.md, lines 803-805; manuscript p. 243.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (9.19 confidence set for a ratio)

**Depends on:** Definition (9.19 test statistic inversion), Result (9.19 coverage of an inverted test), Example (9.17 ratio of coefficients)

**Statement.**
Now suppose that the parameter of interest $\theta=r(\beta)$ is a nonlinear function of the coefficient vector $\beta$. In this case the standard confidence interval for $\theta$ is the set $\widehat{C}$ as in (9.16) where $\widehat{\theta}=r(\widehat{\beta})$ is the point estimator and $s(\widehat{\theta})=\sqrt{\widehat{𝑹}^{\prime} \widehat{𝑽} _ {\widehat{\beta}} \widehat{𝑹}}$ is the delta method standard error. This confidence interval is inverting the t-test based on the nonlinear hypothesis $r(\beta)=\theta$. The trouble is that in Section 9.17 we learned that there is no unique t-statistic for tests of nonlinear hypotheses and that the choice of parameterization matters greatly.

For example, if $\theta=\beta _ {1} / \beta _ {2}$ then the coverage probability of the standard interval (9.16) is 1 minus the probability of the Type I error, which as shown in Table 8.2 can be far from the nominal 5\%.

In this example a good solution is the same as discussed in Section 9.17 - to rewrite the hypothesis as a linear restriction. The hypothesis $\theta=\beta _ {1} / \beta _ {2}$ is the same as $\theta \beta _ {2}=\beta _ {1}$. The t-statistic for this restriction is

$$
    T(\theta)=\frac{\widehat{\beta} _ {1}-\widehat{\beta} _ {2} \theta}{\left(𝑹^{\prime} \widehat{𝑽} _ {\widehat{\beta}} 𝑹\right)^{1 / 2}}
$$

where

$$
    𝑹=\binom{1}{-\theta}
$$

and $\widehat{𝑽} _ {\widehat{\beta}}$ is the covariance matrix for ( $\widehat{\beta} _ {1} \widehat{\beta} _ {2}$ ). A 95\% confidence interval for $\theta=\beta _ {1} / \beta _ {2}$ is the set of values of $\theta$ such that $\vert T(\theta)\vert \leq 1.96$. Since $T(\theta)$ is a nonlinear function of $\theta$ one method to find the confidence set is grid search over $\theta$.

**Referenced equations:**

$$
    \widehat{C}=[\widehat{\theta}-1.96 \times s(\widehat{\theta}), \quad \widehat{\theta}+1.96 \times s(\widehat{\theta})]=\lbrace\theta:\vert T(\theta)\vert \leq 1.96\rbrace . \qquad (9.16)
$$

**Note (printed slip).** The text says the Type I error of the ratio test is “shown in Table 8.2”; Chapter 8 has no such table, and the simulation results for β₁/β₂ = θ₀ are in Table 9.3 (Section 9.17).

**Note (addendum).** Mathematical completion (closed-form Fieller (1954) quadratic solution without grid search): Let $\widehat{𝑽} _ {\widehat{\beta},(1,2)} = \bigl[\substack{v _ {11}\cr v _ {12}}\mkern4mu \substack{v _ {12}\cr v _ {22}}\bigr] \gt 0$ ($\det\widehat{𝑽} _ {\widehat{\beta},(1,2)} = v _ {11}v _ {22} - v _ {12}^{2} \gt 0$) and $c \gt 0$ ($c = 1.96$). Squaring $\vert T(\theta)\vert \le c$ rewrites the inverted set $\widehat{C} _ {\mathrm{F}} = \lbrace\theta \in ℝ : (\widehat{\beta} _ {1} - \widehat{\beta} _ {2}\theta)^{2} \le c^{2}(v _ {11} - 2v _ {12}\theta + v _ {22}\theta^{2})\rbrace = \lbrace\theta \in ℝ : A\theta^{2} - 2B\theta + C \le 0\rbrace$ as a closed-form quadratic sublevel set with $A := \widehat{\beta} _ {2}^{2} - c^{2}v _ {22}$, $B := \widehat{\beta} _ {1}\widehat{\beta} _ {2} - c^{2}v _ {12}$, $C := \widehat{\beta} _ {1}^{2} - c^{2}v _ {11}$, and reduced discriminant $\frac{\Delta}{4} := B^{2} - AC = c^{2}\det(\widehat{𝑽} _ {\widehat{\beta},(1,2)})[W _ {12}(0, 0) - c^{2}]$, where $W _ {12}(0, 0) := (\widehat{\beta} _ {1}, \widehat{\beta} _ {2})\widehat{𝑽} _ {\widehat{\beta},(1,2)}^{-1}(\widehat{\beta} _ {1}, \widehat{\beta} _ {2})^{\prime}$ is the joint ${2}$-df Wald statistic for $\beta _ {1} = \beta _ {2} = 0$: (1) if $\vert t _ {2}\vert := \vert\widehat{\beta} _ {2}\vert/\sqrt{v _ {22}} \gt c$ ($A \gt 0$, i.e. $\beta _ {2} = 0$ is rejected at level $\alpha$), then $W _ {12}(0, 0) \ge t _ {2}^{2} \gt c^{2}$ forces ${\Delta \gt 0}$ automatically, so $\widehat{C} _ {\mathrm{F}} = [\frac{B - \sqrt{\Delta/4}}{A},\thinspace \frac{B + \sqrt{\Delta/4}}{A}]$ is a **nonempty compact interval**; (2) if $\vert t _ {2}\vert \lt c$ ($A \lt 0$, weak denominator) and $W _ {12}(0, 0) \gt c^{2}$ (${\Delta \gt 0}$), $\widehat{C} _ {\mathrm{F}} = (-\infty, \frac{B + \sqrt{\Delta/4}}{A}] \cup [\frac{B - \sqrt{\Delta/4}}{A}, +\infty)$ is the **union of two disjoint unbounded rays**; (3) if $\vert t _ {2}\vert \lt c$ and $W _ {12}(0, 0) \le c^{2}$ (${\Delta \le 0}$), $\widehat{C} _ {\mathrm{F}} = ℝ$ (with boundary $\vert t _ {2}\vert = c$ yielding a half-line when $B \neq 0$ and $ℝ$ when $B = 0$; Fieller (1954); Dufour (1997, Theorem 3.1)). Note also that at $\beta _ {2} = 0$ with $\beta _ {1} \neq 0$, $T(\theta)$ is undefined for $\theta = \beta _ {1}/\beta _ {2}$, whereas for any fixed $\theta \in ℝ$ the linear-form test rejects $\beta _ {1} = \theta\beta _ {2}$ w.p.a. 1.

**Note.** Section 9.19 Confidence Intervals by Test Inversion. Source passage: Ch_09/Ch_09.md, lines 823-839; manuscript p. 243-244.

**Note (references).** (1) Dufour, Jean-Marie (1997): “Some impossibility theorems in econometrics with applications to structural and dynamic models,” *Econometrica*, 65, 1365-1387. · [DOI 10.2307/2171740](https://doi.org/10.2307/2171740) (2) Fieller, Edgar C. (1954): “Some problems in interval estimation,” *Journal of the Royal Statistical Society: Series B*, 16, 175-185. · [DOI 10.1111/j.2517-6161.1954.tb00159.x](https://doi.org/10.1111/j.2517-6161.1954.tb00159.x)

---

### Example (9.19 experience at peak wages)

**Depends on:** Example (9.19 confidence set for a ratio), Example (Section 4.19 Empirical Example)

**Statement.**
For example, in the wage equation

$$
    \log (\mathit{wage})=\beta _ {1} \mathit{experience}+\beta _ {2} \mathit{experience}{ }^{2} / 100+\cdots
$$

the highest expected wage occurs at $\mathit{experience}=-50 \beta _ {1} / \beta _ {2}$. From Table 4.1 we have the point estimate $\widehat{\theta}=29.8$ and we can calculate the standard error $s(\widehat{\theta})=0.022$ for a 95\% confidence interval [29.8, 29.9]. However, if we instead invert the linear form of the test we numerically find the interval [29.1, 30.6] which is much larger. From the evidence presented in Section 9.17 we know the first interval can be quite inaccurate and the second interval is greatly preferred.

**Note (printed slip).** The text takes the point estimate “From Table 4.1”; the wage regression with experience and its square is Table 4.2 (Section 4.19).

**Note (addendum).** Mathematical completion (concavity requirement and numerical audit of $s(\widehat{\theta}){}$): First, $x \mapsto \beta _ {1}x + \beta _ {2}x^{2}/100$ attains a unique global *maximum* (rather than minimum or flat line) at $\theta = -50\beta _ {1}/\beta _ {2}$ if and only if $\beta _ {2} \lt 0$. Second, a mathematical check against Table 4.2 (`Example (Section 4.19 Empirical Example)`: $\widehat{\beta} _ {1} = 0.034$, $\sqrt{v _ {11}} = 0.001$, $\widehat{\beta} _ {2} = -0.056$, $\sqrt{v _ {22}} = 0.002$) reveals a numerical slip in the printed delta-method standard error $s(\widehat{\theta}) = 0.022$ (and $[29.8, 29.9]$): applying `Example (9.19 confidence set for a ratio)` to $\theta = -50\beta _ {1}/\beta _ {2}$ with $g := c^{2}v _ {22}/\widehat{\beta} _ {2}^{2} \approx 1.96^{2}(0.002/0.056)^{2} \approx 0.0049 \ll 1$ ($\vert t _ {2}\vert \approx 28 \gg 1.96$) yields the exact Fieller half-width identity $\frac{U _ {\mathrm{F}} - L _ {\mathrm{F}}}{2} = \frac{c}{1 - g}\sqrt{s(\widehat{\theta})^{2} - g\frac{2500(v _ {11}v _ {22} - v _ {12}^{2})}{\widehat{\beta} _ {2}^{2}v _ {22}}} \le \frac{c}{1 - g}\thinspace s(\widehat{\theta}) \approx 1.970\thinspace s(\widehat{\theta})$. Consequently, the inverted linear-form interval $[29.1, 30.6]$ (half-width ${\approx 0.75}$) mathematically implies $s(\widehat{\theta}) \ge 0.75/1.970 \approx 0.38$ (matching $\frac{50}{\vert\widehat{\beta} _ {2}\vert}\sqrt{v _ {11} - 2(\widehat{\beta} _ {1}/\widehat{\beta} _ {2})v _ {12} + (\widehat{\beta} _ {1}/\widehat{\beta} _ {2})^{2}v _ {22}} \approx 0.383$ under $\mathop{\mathrm{corr}}\nolimits(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}) \approx -0.96$, where $0.383 \times \vert\widehat{\beta} _ {2}\vert \approx 0.0215 \simeq 0.022$ accounts for the missing $\vert\widehat{\beta} _ {2}\vert^{-1}$ factor in ${0.022}$); when $\vert t _ {2}\vert \approx 28$ is strongly identified ($g \approx 0.005$), the correctly computed delta-method interval $29.8 \pm 1.96(0.383) \approx [29.1, 30.6]$ and the Fieller interval nearly coincide, whereas Fieller's advantage becomes decisive when $\vert t _ {2}\vert$ is moderate or small.

**Note.** Table 4.2 (Section 4.19) supplies the wage regression estimates. Section 9.19 Confidence Intervals by Test Inversion. Source passage: Ch_09/Ch_09.md, lines 841-847; manuscript p. 244.

---

### Example (9.20 two Bonferroni comparisons)

**Depends on:** Result (9.20 Bonferroni correction)

**Statement.**
To illustrate, suppose we have two coefficient estimates with individual p-values 0.04 and 0.15. Based on a conventional 5\% level the standard individual tests would suggest that the first coefficient estimate is "significant" but not the second. A Bonferroni 5\% test, however, does not reject as it would require that the smallest p-value be smaller than 0.025, which is not the case in this example. Alternatively, the Bonferroni familywise p-value is $0.04 \times 2=0.08$, which is not significant at the $5 {\char"25}$ level.

In contrast, if the two p-values were 0.01 and 0.15, then the Bonferroni familywise p-value would be $0.01 \times 2=0.02$, which is significant at the $5 {\char"25}$ level.

**Note (addendum).** Mathematical completion: Comparing with Holm's step-down procedure (`Result (9.20 Bonferroni correction)`, Holm (1979, Theorem 1)): at $k = 2$ and $\alpha = 0.05$, the global rejection event $\lbrace p _ {(1)} \lt 0.025\rbrace$ is identical for Bonferroni and Holm (so neither rejects for $(0.04, 0.15)$ and both reject $ℍ _ {1}$ for $(0.01, 0.15){}$), while if the second p-value were ${0.04}$ alongside ${0.01}$, Holm would reject *both* hypotheses (${0.01 \lt 0.025}$ and ${0.04 \lt 0.05}$) with strong FWER ${\le 0.05}$, whereas Bonferroni would reject only the first.

**Note.** Section 9.20 Multiple Tests and Bonferroni Corrections. Source passage: Ch_09/Ch_09.md, lines 877-879; manuscript p. 245.

**Note (references).** (1) Holm, Sture (1979): “A simple sequentially rejective multiple test procedure,” *Scandinavian Journal of Statistics*, 6, 65-70. · [JSTOR: 4615733](https://www.jstor.org/stable/4615733)

---

### Example (9.21 power against a positive mean)

**Depends on:** Definition (9.5 Type II error and power)

**Statement.**
The **power** of a test is the probability of rejecting $ℍ _ {0}$ when $ℍ _ {1}$ is true.

For simplicity suppose that $Y _ {i}$ is i.i.d. $\mathrm{N}\left(\theta, \sigma^{2}\right)$ with $\sigma^{2}$ known, consider the t-statistic $T(\theta)=\sqrt{n}(\bar{Y}-\theta) / \sigma$, and tests of $ℍ _ {0}: \theta=0$ against $ℍ _ {1}: \theta\gt0$. We reject $ℍ _ {0}$ if $T=T(0)\gt c$. Note that

$$
    T=T(\theta)+\sqrt{n} \theta / \sigma
$$

and $T(\theta)$ has an exact $\mathrm{N}(0,1)$ distribution. This is because $T(\theta)$ is centered at the true mean $\theta$, while the test statistic $T(0)$ is centered at the (false) hypothesized mean of 0.

The power of the test is

$$
    ℙ[T\gt c \mid \theta]=ℙ[\mathrm{Z}+\sqrt{n} \theta / \sigma\gt c]=1-\Phi(c-\sqrt{n} \theta / \sigma) .
$$

This function is monotonically increasing in $\mu$ and $n$, and decreasing in $\sigma$ and $c$.

Notice that for any $c$ and ${\theta \neq 0}$ the power increases to 1 as $n \rightarrow \infty$. This means that for $\theta \in ℍ _ {1}$ the test will reject $ℍ _ {0}$ with probability approaching 1 as the sample size gets large. We call this property **test consistency**.

**Note (printed slip).** After the power formula the text says the function is “monotonically increasing in μ and n”; no μ appears in this example and the mean is θ, so read “increasing in θ and n”.

**Note (printed slip).** The text says “for any c and θ ≠ 0 the power increases to 1 as n → ∞”; for this one-sided test (reject when T > c) that holds only for θ > 0, the alternative ℍ₁, while for θ < 0 the power 1 − Φ(c − √n θ/σ) tends to 0.

**Note (addendum).** Mathematical completion: Assuming ${\sigma \gt 0}$, for $Y _ {1}, \dots, Y _ {n} \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(\theta, \sigma^{2})$ the family has strict monotone likelihood ratio in $\bar{Y}$, so by the Neyman–Pearson Lemma (`hansen_2022_probabilitystatistics :: Theorem 13.5`, `hansen_2022_probabilitystatistics :: Result (13.11 most powerful normal mean test)`) the test $\lbrace T(0) \gt \Phi^{-1}(1 - \alpha)\rbrace$ is the **exact finite-sample uniformly most powerful (UMP)** $\text{level-}\alpha$ test of $ℍ _ {0} : \theta \le 0$ against $ℍ _ {1} : \theta \gt 0$, with partial derivatives $\frac{\partial\pi}{\partial\theta} = \frac{\sqrt{n}}{\sigma}\phi(c - \frac{\sqrt{n}\theta}{\sigma}) \gt 0$ for all $\theta \in ℝ$, $\frac{\partial\pi}{\partial n} = \frac{\theta}{2\sqrt{n}\sigma}\phi(c - \frac{\sqrt{n}\theta}{\sigma})$ (strictly positive iff ${\theta \gt 0}$, strictly negative when ${\theta \lt 0}$), and $\frac{\partial\pi}{\partial\sigma} = -\frac{\sqrt{n}\theta}{\sigma^{2}}\phi(c - \frac{\sqrt{n}\theta}{\sigma})$ (strictly negative iff ${\theta \gt 0}$).

**Note.** Section 9.21 Power and Test Consistency. Source passage: Ch_09/Ch_09.md, lines 883-901; manuscript p. 245.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Example (9.22 one-sided power curves)

**Depends on:** Definition (9.22 asymptotic local power)

**Statement.**
In Figure 9.3(a) we plot the local power function $\pi(\delta)$ as a function of $\delta \in[-1,4]$ for tests of asymptotic size $\alpha=0.05$ and $\alpha=0.01$. $\delta=0$ corresponds to the null hypothesis so $\pi(\delta)=\alpha$. The power functions are monotonically increasing in $\delta$. Note that the power is lower than $\alpha$ for ${\delta\lt0}$ due to the one-sided nature of the test.

We can see that the power functions are ranked by $\alpha$ so that the test with $\alpha=0.05$ has higher power than the test with $\alpha=0.01$. This is the inherent trade-off between size and power. Decreasing size induces a decrease in power, and conversely.

*[Figure 9.3: image not reproduced; see manuscript p. 248.]*
(a) One-Sided t Test  (b) Vector Case
Figure 9.3: Asymptotic Local Power Function

**Note (printed slip).** In Figure 9.3(a) the lower power curve is labelled α = 0.1; it is the curve for α = 0.01 (the text plots sizes 0.05 and 0.01 and puts 50% power for the 1% test at δ = 2.33), since a test of size 0.1 would have higher power than the 5% test.

**Note (addendum).** Mathematical completion: For any $0 \lt \alpha _ {1} \lt \alpha _ {2} \lt 1$, strict monotonicity of $\Phi^{-1}$ on $(0, 1)$ gives $c(\alpha _ {1}) = \Phi^{-1}(1 - \alpha _ {1}) \gt \Phi^{-1}(1 - \alpha _ {2}) = c(\alpha _ {2})$ (${2.32635 \gt 1.64485}$ for $\alpha _ {1} = 0.01 \lt \alpha _ {2} = 0.05$), so strict monotonicity of $\Phi$ on $ℝ$ implies $\pi _ {\alpha _ {1}}(\delta) = \Phi(\delta - c(\alpha _ {1})) \lt \Phi(\delta - c(\alpha _ {2})) = \pi _ {\alpha _ {2}}(\delta)$ for every $\delta \in ℝ$.

**Note.** Section 9.22 Asymptotic Local Power. Source passage: Ch_09/Ch_09.md, lines 979-985; manuscript p. 247-248.

---

### Example (9.22 married female wage premium)

**Depends on:** Definition (9.22 asymptotic local power), Result (9.22 standardized local departure), Example (Section 4.19 Empirical Example)

**Statement.**
For example, from Table 4.2 the standard error for the coefficient on "Married Female" is 0.010. Thus, in this example $\delta=1$ corresponds to $\theta _ {n}=0.010$ or an 1.0\% wage premium for married females. Our calculations show that the asymptotic power of a one-sided 5\% test against this alternative is about 26\%.

**Note (addendum).** Mathematical completion: At $\delta = 1$ ($\theta _ {n} = 0.010$, one standard error above ${0}$), the one-sided $5{\char"25}$ asymptotic local power is $\Phi(1 - \Phi^{-1}(0.95)) \approx \Phi(-0.64485) \approx 0.25951 \simeq 26{\char"25}$, whereas the two-sided $5{\char"25}$ asymptotic local power from `Theorem 9.10` is even smaller: $\Phi(1 - \Phi^{-1}(0.975)) + \Phi(-1 - \Phi^{-1}(0.975)) \approx 0.1685 + 0.0015 = 17.0{\char"25}$.

**Note.** The standard error for the Married Female coefficient comes from Table 4.2. Section 9.22 Asymptotic Local Power. Source passage: Ch_09/Ch_09.md, lines 995-995; manuscript p. 248.

---

### Example (9.22 sample size for equal power)

**Depends on:** Definition (9.22 asymptotic local power), Result (9.22 standardized local departure)

**Statement.**
The difference between power functions can be measured either vertically or horizontally. For example, in Figure 9.3(a) there is a vertical dashed line at $\delta=1$, showing that the asymptotic local power function $\pi(\delta)$ equals 26\% for $\alpha=0.0$, and 9\% for $\alpha=0.01$. This is the difference in power across tests of differing size, holding fixed the parameter in the alternative.

A horizontal comparison can also be illuminating. To illustrate, in Figure 9.3(a) there is a horizontal dashed line at 50\% power. 50\% power is a useful benchmark as it is the point where the test has equal odds of rejection and acceptance. The dotted line crosses the two power curves at $\delta=1.65(\alpha=0.05)$ and $\delta=2.33(\alpha=0.01)$. This means that the parameter $\theta$ must be at least 1.65 standard errors above the hypothesized value for a one-sided 5\% test to have 50\% (approximate) power, and 2.33 standard errors for a one-sided 1\% test.

The ratio of these values (e.g. ${2.33} / 1.65=1.41$ ) measures the relative parameter magnitude needed to achieve the same power. (Thus, for a 1\% size test to achieve 50\% power, the parameter must be 41\% larger than for a 5\% size test.) Even more interesting, the square of this ratio (e.g. $1.41^{2}=2$ ) is the increase in sample size needed to achieve the same power under fixed parameters. That is, to achieve 50\% power, a 1\% size test needs twice as many observations as a 5\% size test. This interpretation follows by the following informal argument. By definition and (9.17) $\delta=h / \sqrt{V _ {\theta}}=\sqrt{n}\left(\theta _ {n}-\theta _ {0}\right) / \sqrt{V _ {\theta}}$. Thus holding $\theta$ and $V _ {\theta}$ fixed, $\delta^{2}$ is proportional to $n$.

**Referenced equations:**

$$
    \theta _ {n}=r\left(\beta _ {n}\right)=\theta _ {0}+n^{-1 / 2} h \qquad (9.17)
$$

**Note (printed slip).** The text says the local power at δ = 1 “equals 26% for α = 0.0”; read α = 0.05, the 5% test of the preceding paragraph.

**Note (addendum).** Mathematical completion: More generally, for any target local power $\pi^{\ast} \in (\alpha, 1)$, inverting $\Phi(\delta - \Phi^{-1}(1 - \alpha)) = \pi^{\ast}$ gives the required standardized departure $\delta(\alpha, \pi^{\ast}) = \Phi^{-1}(1 - \alpha) + \Phi^{-1}(\pi^{\ast})$ and approximate sample size $n(\alpha, \pi^{\ast}) = \frac{V _ {\theta}}{(\theta - \theta _ {0})^{2}}[\Phi^{-1}(1 - \alpha) + \Phi^{-1}(\pi^{\ast})]^{2}$; at $\pi^{\ast} = 0.50$ ($\Phi^{-1}(0.50) = 0$), $\delta(0.05, 0.50) = \Phi^{-1}(0.95) \approx 1.64485 \simeq 1.65$ and $\delta(0.01, 0.50) = \Phi^{-1}(0.99) \approx 2.32635 \simeq 2.33$ (with $\pi _ {0.01}(1) = \Phi(1 - 2.32635) \approx 0.0924 \simeq 9{\char"25}$), giving ratio $2.32635/1.64485 \approx 1.41432 \simeq 1.41$ and sample-size factor $(1.41432)^{2} \approx 2.0003 \simeq 2$.

**Note.** Section 9.22 Asymptotic Local Power. Source passage: Ch_09/Ch_09.md, lines 997-1001; manuscript p. 248-249.

---

### Example (9.23 dimension and local power)

**Depends on:** Theorem 9.11

**Statement.**
Figure 9.3(b) plots $\pi(\lambda)$ as a function of $\lambda$ for $q=1, q=2$, and $q=3$, and $\alpha=0.05$. The asymptotic power functions are monotonically increasing in $\lambda$ and asymptote to one.

Figure 9.3(b) also shows the power loss for fixed non-centrality parameter $\lambda$ as the dimensionality of the test increases. The power curves shift to the right as $q$ increases, resulting in a decrease in power. This is illustrated by the dashed line at 50\% power. The dashed line crosses the three power curves at $\lambda=3.85(q=1), \lambda=4.96(q=2)$, and $\lambda=5.77(q=3)$. The ratio of these $\lambda$ values correspond to the relative sample sizes needed to obtain the same power. Thus increasing the dimension of the test from $q=1$ to $q=2$ requires a 28\% increase in sample size, or an increase from $q=1$ to $q=3$ requires a 50\% increase in sample size, to maintain 50\% power.

**Note (addendum).** Mathematical completion: The strict rightward shift of the power curves as $q$ increases for fixed ${\lambda \gt 0}$ and $\alpha \in (0, 1)$ is a general theorem of Das Gupta and Perlman (1974, Theorem 2.1): $\pi _ {q}(\lambda) = ℙ[\chi _ {q}^{2}(\lambda) \gt G _ {q}^{-1}(1 - \alpha)]$ is **strictly decreasing** in $q \ge 1$ for every ${\lambda \gt 0}$ and $\alpha \in (0, 1)$ (in particular, adding $q - q _ {1}$ true nuisance restrictions with orthogonal estimator errors leaves $\lambda = h^{\prime}𝑽 _ {\theta}^{-1}h$ unchanged while increasing degrees of freedom from $q _ {1}$ to $q$, strictly reducing local power). Numerically, solving $ℙ[\chi _ {q}^{2}(\lambda _ {q}) \gt G _ {q}^{-1}(0.95)] = 0.50$ yields $\lambda _ {1} \approx 3.8415$ (printed ${3.85}$), $\lambda _ {2} \approx 4.9570 \simeq 4.96$, and $\lambda _ {3} \approx 5.7662 \simeq 5.77$, with exact ratios $\lambda _ {2}/\lambda _ {1} \approx 1.290$ ($4.96/3.85 \approx 1.288$, roughly $28{\char"25}\text{–}29{\char"25}$) and $\lambda _ {3}/\lambda _ {1} \approx 1.501 \simeq 1.50$ ($50{\char"25}$ sample-size increase, since $\lambda = n(\theta _ {n} - \theta _ {0})^{\prime}𝑽 _ {\theta}^{-1}(\theta _ {n} - \theta _ {0})$ scales linearly with $n$ for fixed $(\theta _ {n} - \theta _ {0}, 𝑽 _ {\theta}){}$).

**Note.** Section 9.23 Asymptotic Local Power, Vector Case. Source passage: Ch_09/Ch_09.md, lines 1071-1073; manuscript p. 250.

**Note (references).** (1) Das Gupta, Somesh and Michael D. Perlman (1974): “Power of the noncentral F-test: Effect of additional variates on Hotelling's T²-test,” *Journal of the American Statistical Association*, 69, 174-180. · [DOI 10.1080/01621459.1974.10480147](https://doi.org/10.1080/01621459.1974.10480147)

---

[Previous part](part_01.md) · End of [`examples_ch09`](../examples_ch09.md)
