[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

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
