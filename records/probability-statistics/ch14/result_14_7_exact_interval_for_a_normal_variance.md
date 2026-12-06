[Probability and Statistics: records](../README.md) / [`ch14`](README.md)

### Result (14.7 exact interval for a normal variance)

**Depends on:** Definition 14.3, Theorem 6.12

**Regime.** Normal sampling with unknown mean and variance, using the sample variance and chi-square quantiles with n minus one degrees of freedom.

**Delivers.** An exact asymmetric interval for the population variance with a nonnegative lower endpoint.

**Statement.**
Let $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ with mean $\mu$, variance $\sigma^{2}$ with estimators $\widehat{\mu}=\bar{X} _ {n}$ for $\mu$ and $s^{2}$ for $\sigma^{2}$.

Let $G(x)$ denote the $\chi _ {n-1}^{2}$ distribution and set $q _ {\alpha / 2}$ and $q _ {1-\alpha / 2}$ to be the $\alpha / 2$ and $1-\alpha / 2$ quantiles of this distribution.

Set

$$
    C=\left[\frac{(n-1) s^{2}}{q _ {1-\alpha / 2}}, \quad \frac{(n-1) s^{2}}{q _ {\alpha / 2}}\right] .
$$

This is an exact $1-\alpha$ confidence interval for $\sigma^{2}$.

The interval $C$ is asymmetric about the point estimator $s^{2}$, unlike the intervals (14.1)-(14.3). It also respects the natural boundary $\sigma^{2} \geq 0$ as the lower endpoint is non-negative.

**Referenced equations:**

$$
    C=[\widehat{\theta}-2 s(\widehat{\theta}), \quad \widehat{\theta}+2 s(\widehat{\theta})] . \qquad (14.1)
$$

$$
    C=\left[\widehat{\theta}-Z _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+Z _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.2)
$$

$$
    C=\left[\widehat{\theta}-q _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+q _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.3)
$$

**Proof.**
The variance estimator has the exact distribution

$$
    \frac{(n-1) s^{2}}{\sigma^{2}} \sim \chi _ {n-1}^{2} .
$$

The distribution implies that

$$
    ℙ\left[q _ {\alpha / 2} \leq \frac{(n-1) s^{2}}{\sigma^{2}} \leq q _ {1-\alpha / 2}\right]=1-\alpha .
$$

Rewriting the inequalities we find

$$
    ℙ\left[\frac{(n-1) s^{2}}{q _ {1-\alpha / 2}} \leq \sigma^{2} \leq \frac{(n-1) s^{2}}{q _ {\alpha / 2}}\right]=1-\alpha .
$$

**Note (addendum).** Mathematical completion: Complete hypotheses, asymmetry proof, and non-normality sensitivity (`hansen_2022_econometrics :: Theorem 5.11` specialized to $k = 1$): (1) *Implicit hypotheses and exact pivot*: Assume an i.i.d. sample $X _ {1}, \dots, X _ {n} \sim \mathrm{N}(\mu, \sigma^{2})$ with $n \ge 2$, $\sigma^{2} \gt 0$, and $\alpha \in (0, 1)$ (for $n = 1$, $s^{2}$ and $\chi^{2} _ {n-1}$ are undefined; for $\sigma^{2} = 0$, $(n - 1)s^{2}/\sigma^{2} = 0/0$ and $C = [0, 0]$ has coverage $1 \ne 1 - \alpha$). Under $n \ge 2$ and $\sigma^{2} \gt 0$, part 2 of `Theorem 6.12` gives $Q := (n - 1)s^{2}/\sigma^{2} \sim \chi^{2} _ {n-1}$, whose Lebesgue density on $(0, \infty)$ is continuous and strictly positive; thus $G : (0, \infty) \to (0, 1)$ is a strictly increasing $C^{\infty}$ bijection with $0 \lt q _ {\alpha/2} \lt q _ {1-\alpha/2} \lt \infty$, $ℙ[Q = q _ {\alpha/2}] = 0$, and $ℙ[s^{2} \gt 0] = 1$. On $\lbrace s^{2} \gt 0\rbrace$ with $\sigma^{2}, q _ {\alpha/2}, q _ {1-\alpha/2} \gt 0$, reciprocating $q _ {\alpha/2} \le (n - 1)s^{2}/\sigma^{2} \le q _ {1-\alpha/2}$ reverses the inequalities and yields $ℙ[\sigma^{2} \in C] = G(q _ {1-\alpha/2}) - G(q _ {\alpha/2}) = 1 - \alpha$, with $L \gt 0$ almost surely. (2) *Asymmetry and containment of* $s^{2}$: For all $n \ge 2$ and $\alpha \in (0, 1)$ on $\lbrace s^{2} \gt 0\rbrace$, the inverse-chi-square quantile sum $u \mapsto (n - 1)(q _ {u}^{-1} + q _ {1-u}^{-1})$ is strictly decreasing on $u \in (0, 1/2)$ toward $2(n - 1)/q _ {1/2} \gt 2$ (since the $\chi^{2} _ {n-1}$ median satisfies $q _ {1/2} \lt n - 1$; Chen and Rubin (1986, Theorem 1)), so $\frac{1}{2}(L + U) \gt s^{2}$ and $U - s^{2} \gt s^{2} - L$ whenever $s^{2} \in C$; note that $s^{2} \in C \iff q _ {\alpha/2} \le n - 1 \le q _ {1-\alpha/2} \iff \alpha \le 2(1 - G(n - 1))$, which holds for all $\alpha \le 2(1 - G _ {1}(1)) \approx 0.6346$ across every $n \ge 2$ (whereas as ${\alpha \uparrow 1}$, both quantiles approach $q _ {1/2} \lt n - 1$ so $s^{2} \lt L$). (3) *Failure under non-normality*: Unlike the Student $t$-interval `Result (14.4 exact interval for a normal mean)` (which remains asymptotically valid for any $F$ with $0 \lt \sigma^{2} \lt \infty$ by `Definition (14.3 Student-based interval)`), the $\chi^{2} _ {n-1}$ variance interval is *not* asymptotically valid under non-normal sampling: for i.i.d. $X _ {i} \sim F$ with $0 \lt \sigma^{2} \lt \infty$, $𝔼 _ {F}[X _ {i}^{4}] \lt \infty$, and excess kurtosis $\kappa = 𝔼 _ {F}[(X _ {i} - \mu)^{4}]/\sigma^{4} - 3 \gt -2$, we have $\sqrt{n}(s^{2}/\sigma^{2} - 1) \xrightarrow{d} \mathrm{N}(0, \kappa + 2)$ (van der Vaart (1998, Example 3.2)) while $(q _ {1-\alpha/2} - (n - 1))/\sqrt{2(n - 1)} \to Z _ {1-\alpha/2}$ and $(q _ {\alpha/2} - (n - 1))/\sqrt{2(n - 1)} \to -Z _ {1-\alpha/2}$, so $\lim _ {n\to\infty}ℙ _ {F}[\sigma^{2} \in C] = 2\Phi(Z _ {1-\alpha/2}\sqrt{2/(\kappa + 2)}) - 1 \ne 1 - \alpha$ whenever ${\kappa \ne 0}$ (undercovering for heavy-tailed laws with ${\kappa \gt 0}$; van der Vaart (1998, Example 3.3)).

**Note.** The passage preceding the interval gives the chi-square pivot, brackets it with its two quantiles and solves the inequalities for the variance. Section 14.7 Confidence Interval for the Variance. Source passage: Ch_14/Ch_14.md, lines 195-195, 202-202, 215-223; proof lines 196-200, 203-213; manuscript p. 299.

**Note (references).** (1) Chen, Jeesen and Herman Rubin (1986): “Bounds for the difference between median and mean of gamma and Poisson distributions,” *Statistics and Probability Letters*, 4, 281-283. · [DOI 10.1016/0167-7152(86)90044-1](https://doi.org/10.1016/0167-7152%2886%2990044-1) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch14/ExactAndAsymptoticIntervals.lean#L477-L586)
