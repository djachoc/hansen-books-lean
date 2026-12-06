[Probability and Statistics: records](../README.md) / [`ch14`](README.md)

### Result (14.4 exact interval for a normal mean)

**Depends on:** Definition (14.3 Student-based interval), Definition 14.3, Theorem 6.13

**Regime.** Normal sampling with unknown mean and variance, sample standard deviation, and a Student critical value with n minus one degrees of freedom.

**Delivers.** Exact coverage of the two-sided Student interval for the population mean.

**Statement.**
The student-based interval (14.3) is designed for the mean in the normal sampling model. The degrees of freedom for the critical value is $n-1$.

Let $X \sim \mathrm{\nobreakspace N}\left(\mu, \sigma^{2}\right)$ with estimators $\widehat{\mu}=\bar{X} _ {n}$ for $\mu$ and $s^{2}$ for $\sigma^{2}$. The standard error for $\widehat{\mu}$ is $s(\widehat{\mu})=s / n^{1 / 2}$. The interval (14.3) equals

$$
    C=\left[\widehat{\mu}-q _ {1-\alpha / 2} s / n^{1 / 2}, \quad \widehat{\mu}+q _ {1-\alpha / 2} s / n^{1 / 2}\right] .
$$

We have calculated that the interval $C$ is a $1-\alpha$ confidence interval.

**Referenced equations:**

$$
    C=\left[\widehat{\theta}-q _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+q _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.3)
$$

**Proof.**
To calculate the coverage probability let $\mu$ be the true value. Then

$$
    ℙ[\mu \in C]=ℙ\left[\widehat{\mu}-q _ {1-\alpha / 2} s / n^{1 / 2} \leq \mu \leq \widehat{\mu}+q _ {1-\alpha / 2} s / n^{1 / 2}\right] .
$$

The first step is to subtract $\widehat{\mu}$ from the three components of the equation. This yields

$$
    ℙ\left[-q _ {1-\alpha / 2} s / n^{1 / 2} \leq \mu-\widehat{\mu} \leq q _ {1-\alpha / 2} s / n^{1 / 2}\right] .
$$

Multiply by $-1$ and switch the inequalities

$$
    ℙ\left[q _ {1-\alpha / 2} s / n^{1 / 2} \geq \widehat{\mu}-\mu \geq-q _ {1-\alpha / 2} s / n^{1 / 2}\right] .
$$

Rewrite as

$$
    ℙ\left[-q _ {1-\alpha / 2} s / n^{1 / 2} \leq \widehat{\mu}-\mu \leq q _ {1-\alpha / 2} s / n^{1 / 2}\right] .
$$

Divide by $s / n^{1 / 2}$ and use the fact that the middle term is the t-ratio

$$
    ℙ\left[-q _ {1-\alpha / 2} \leq T \leq q _ {1-\alpha / 2}\right] .
$$

Use the fact that $-q _ {1-\alpha / 2}=q _ {\alpha / 2}$ and then evaluate the probability

$$
    ℙ\left[q _ {\alpha / 2} \leq T \leq q _ {\alpha-1 / 2}\right]=G\left(q _ {1-\alpha / 2}\right)-G\left(q _ {\alpha / 2}\right)=1-\frac{\alpha}{2}-\frac{\alpha}{2}=1-\alpha .
$$

Here, $G(x)$ is the distribution function of the student t with $n-1$ degrees of freedom

**Note (printed slip).** The last display of the coverage calculation prints the upper cutoff as $q _ {\alpha-1/2}$. Read $q _ {1-\alpha/2}$, as in the preceding display and in $G(q _ {1-\alpha/2})$ on the same line.

**Note (addendum).** Mathematical completion: Complete hypotheses and proof steps (`hansen_2022_econometrics :: Theorem 5.9` specialized to $k = 1$ intercept-only normal sampling): (1) *Implicit hypotheses*: Assume an i.i.d. random sample $X _ {1}, \dots, X _ {n} \sim \mathrm{N}(\mu, \sigma^{2})$ with sample size $n \ge 2$ (for $n = 1$, $s^{2} = (n - 1)^{-1}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2}$ is ${0}/0$ and $t _ {n-1}$ is undefined), non-degenerate variance $\sigma^{2} \gt 0$, and $\alpha \in (0, 1)$. Counterexample at $\sigma^{2} = 0$: then $X _ {i} = \mu$ and $s = 0$ almost surely, so dividing by $s/n^{1/2}$ in the proof divides by zero while $C = [\mu, \mu]$ has coverage $1 \ne 1 - \alpha$. (2) *Almost-sure positivity of* $s/n^{1/2}$: Under $n \ge 2$ and $\sigma^{2} \gt 0$, part 2 of `Theorem 6.12` gives $(n - 1)s^{2}/\sigma^{2} \sim \chi^{2} _ {n-1}$, which has a strictly positive Lebesgue density on $(0, \infty)$, so $ℙ[s = 0] = 0$ and $s/n^{1/2} \gt 0$ almost surely; restricting to the $\text{probability-}{1}$ event $\lbrace s \gt 0\rbrace$ preserves probabilities (`Theorem 1.2`) and justifies dividing both inequalities by $s/n^{1/2} \gt 0$ without reversing directions. (3) *Quantile symmetry and lower-endpoint atomlessness*: By `Theorem 6.13` (and `Theorem 5.20`), $T = \sqrt{n}(\bar{X} _ {n} - \mu)/s \sim t _ {n-1}$, whose Lebesgue density $f _ {n-1}(u) = \frac{\Gamma(n/2)}{\sqrt{(n-1)\pi}\thinspace\Gamma((n-1)/2)}(1 + \frac{u^{2}}{n-1})^{-n/2} \gt 0$ is continuous, strictly positive, and even on $ℝ$; hence $G : ℝ \to (0, 1)$ is a strictly increasing $C^{\infty}$ bijection satisfying $G(-x) = \int _ {-\infty}^{-x} f _ {n-1}(u)\thinspace du = \int _ {x}^{\infty} f _ {n-1}(v)\thinspace dv = 1 - G(x)$, giving $q _ {\alpha/2} = G^{-1}(\alpha/2) = -G^{-1}(1 - \alpha/2) = -q _ {1-\alpha/2}$, $ℙ[T = q _ {\alpha/2}] = 0$, and $G(q _ {p}) = p$, so $ℙ[q _ {\alpha/2} \le T \le q _ {1-\alpha/2}] = G(q _ {1-\alpha/2}) - G(q _ {\alpha/2}) = (1 - \alpha/2) - \alpha/2 = 1 - \alpha$.

**Note.** Section 14.4 rewrites the coverage event and evaluates it with the Student distribution function before the concluding sentence. Section 14.4 Confidence Intervals for the Sample Mean under Normal Sampling. Source passage: Ch_14/Ch_14.md, lines 79-85, 125-125; proof lines 87-123; manuscript p. 297-298.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch14/ExactAndAsymptoticIntervals.lean#L57-L155)
