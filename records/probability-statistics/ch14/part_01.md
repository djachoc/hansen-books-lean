[Probability and Statistics: records](../README.md) / [`ch14`](../ch14.md) / part 1 of 2

### Definition 14.1

**Depends on:** Definition 6.5

**Statement.**
**Definition 14.1** An **interval estimator** of a real-valued parameter $\theta$ is an interval $C=[L, U]$ where $L$ and $U$ are statistics.

**Note (addendum).** Mathematical completion: Formally (Neyman (1937); `hansen_2022_econometrics :: Definition (5.10 point and interval estimators)`; `hansen_2022_econometrics :: Definition (7.13 interval estimator)`), on an $n$-observation sample space $(𝒳^{n}, ℬ^{n}, \lbrace ℙ _ {F} : F \in ℱ\rbrace)$, well-posedness requires $L, U : 𝒳^{n} \to ℝ$ (or extended-real $\overline{ℝ} = [-\infty, +\infty]$ to encompass one-sided intervals) to be $(ℬ^{n}, ℬ(\overline{ℝ}))$-measurable statistics (`Definition 6.5`) depending solely on the sample $X$ (free of unknown features of $F$) and satisfying $ℙ _ {F}[L(X) \le U(X)] = 1$ for every $F \in ℱ$ so that $C(X) = [L(X), U(X)]$ is a non-empty closed interval $ℙ _ {F}$-almost surely across the entire model class (on any sample realization with $L(X) \gt U(X)$, the closed interval $[L(X), U(X)] = \lbrace t \in ℝ : L(X) \le t \le U(X)\rbrace$ is empty). Borel measurability of $L$ and $U$ guarantees that for every deterministic $\theta \in ℝ$, the sectionwise coverage event $\lbrace\omega : \theta \in C(X(\omega))\rbrace = \lbrace L(X) \le \theta\rbrace \cap \lbrace\theta \le U(X)\rbrace$ belongs to $ℬ^{n}$. More generally, test inversion (`Definition (14.8 test inversion)`) and auxiliary randomization (`Exercise 14.7`) produce measurable set estimators $C : 𝒳^{n} \to 𝒫(\Theta)$ (`hansen_2022_econometrics :: Definition (7.13 set estimator)`) that need not be single bounded closed intervals.

**Note.** The paragraph after the definition explains that the endpoints are functions of the data and hence random. Section 14.2 Definitions. Source passage: Ch_14/Ch_14.md, lines 11-11; manuscript p. 296.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Neyman, Jerzy (1937): “Outline of a theory of statistical estimation based on the classical theory of probability,” *Philosophical Transactions of the Royal Society of London, Series A*, 236, 333-380. · [DOI 10.1098/rsta.1937.0005](https://doi.org/10.1098/rsta.1937.0005)

---

### Definition 14.2

**Depends on:** Definition 14.1

**Statement.**
**Definition 14.2** The **coverage probability** of an interval estimator $C=[L, U]$ is the probability that the random interval contains the true $\theta$. This is $ℙ[L \leq \theta \leq U]=ℙ[\theta \in C]$.

**Note (addendum).** Mathematical completion: In the frequentist probability $ℙ[L \le \theta \le U] = ℙ[\theta \in C]$ (Neyman (1937); `hansen_2022_econometrics :: Definition (5.10 confidence interval and coverage probability)`; `hansen_2022_econometrics :: Definition (7.13 coverage probability)`), the target parameter $\theta = \theta(F) \in ℝ$ is a deterministic functional $\theta : ℱ \to ℝ$ of the true data-generating distribution $F \in ℱ$ (not a random variable, in contrast to Bayesian posterior credible probability), whereas $L = L(X)$ and $U = U(X)$ are random statistics evaluated under the sample pushforward law $ℙ _ {F}$ induced by $F$. Coverage probability is therefore the distribution-indexed map $F \mapsto ℙ _ {F}[L(X) \le \theta(F) \le U(X)] \in [0, 1]$: in a semiparametric model or parametric model with nuisance parameters, $\theta(F)$ does not uniquely determine $F$, so $ℙ _ {F}[\theta(F) \in C]$ generally varies across the null fiber $ℱ _ {\theta _ {0}} = \lbrace F \in ℱ : \theta(F) = \theta _ {0}\rbrace$ unless $C$ is constructed from an exact pivot over $ℱ _ {\theta _ {0}}$, and reduces to $\vartheta \mapsto ℙ _ {\vartheta}[L(X) \le \vartheta \le U(X)]$ only when $ℱ = \lbrace P _ {\vartheta} : \vartheta \in \Theta\rbrace$ has no nuisance parameters. Note also that on any realization with $L(X) \gt U(X)$, both $C(X) = [L(X), U(X)]$ and $\lbrace L(X) \le \theta(F) \le U(X)\rbrace$ are empty.

**Note.** The following paragraph says that the coverage probability generally depends on the distribution F. Section 14.2 Definitions. Source passage: Ch_14/Ch_14.md, lines 15-15; manuscript p. 296.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Neyman, Jerzy (1937): “Outline of a theory of statistical estimation based on the classical theory of probability,” *Philosophical Transactions of the Royal Society of London, Series A*, 236, 333-380. · [DOI 10.1098/rsta.1937.0005](https://doi.org/10.1098/rsta.1937.0005)

---

### Definition 14.3

**Depends on:** Definition 14.2

**Statement.**
**Definition 14.3** A $1-\alpha$ **confidence interval** for $\theta$ is an interval estimator $C=[L, U]$ which has coverage probability $1-\alpha$.

**Note (addendum).** Mathematical completion: Implicitly assumes $\alpha \in (0, 1)$ (or $[0, 1]$ in boundary cases) and evaluates $ℙ _ {F}[\theta(F) \in C] = 1 - \alpha$ pointwise at the true distribution $F \in ℱ$. Note the crucial formalization distinction between exact nominal coverage $ℙ _ {F}[\theta(F) \in C] = 1 - \alpha$ stated here and the standard conservative $\text{confidence-level-}1 - \alpha$ convention $ℙ _ {F}[\theta(F) \in C] \ge 1 - \alpha$ (Neyman (1937); Lehmann and Romano (2005, Section 3.5); `hansen_2022_econometrics :: Definition (5.10 confidence interval and coverage probability)`; `hansen_2022_econometrics :: Definition (7.13 confidence interval)`): in discrete models (such as the Bernoulli model in `Exercise 14.9`), the map $p \mapsto ℙ _ {p}[p \in C]$ is a piecewise polynomial jumping across parameter values as $p$ crosses observed endpoint values, making exact equality $1 - \alpha$ for all $p \in (0, 1)$ impossible for any non-randomized interval estimator; moreover, `Theorem 14.1` (whose proof writes $ℙ[\theta _ {0} \in C] \ge 1 - \alpha$) as well as Sections 14.3 and 14.9 (when calling wider intervals valid, cf. `hansen_2022_econometrics :: Theorem 5.10`) rely on the conservative $\ge 1 - \alpha$ lower-bound convention.

**Note.** Section 14.2 Definitions. Source passage: Ch_14/Ch_14.md, lines 19-19; manuscript p. 296.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X) (3) Neyman, Jerzy (1937): “Outline of a theory of statistical estimation based on the classical theory of probability,” *Philosophical Transactions of the Royal Society of London, Series A*, 236, 333-380. · [DOI 10.1098/rsta.1937.0005](https://doi.org/10.1098/rsta.1937.0005)

---

### Definition 14.4

**Depends on:** Definition 14.2

**Statement.**
**Definition 14.4** The **asymptotic coverage probability** of interval estimator $C$ is $\liminf\limits _ {n \rightarrow \infty} ℙ[\theta \in C]$.

**Note (addendum).** Mathematical completion: Formally (`hansen_2022_econometrics :: Definition (7.13 asymptotic coverage probability)`), $C$ denotes a sequence of interval estimators $\lbrace C _ {n}\rbrace _ {n \ge 1}$ with $C _ {n} = [L _ {n}(X _ {1}, \dots, X _ {n}), U _ {n}(X _ {1}, \dots, X _ {n})]$ indexed by sample size $n \in ℕ$, and $\liminf _ {n \to \infty} ℙ _ {F}^{(n)}[\theta(F) \in C _ {n}] \in [0, 1]$ is evaluated pointwise at a single fixed data-generating distribution $F \in ℱ$ (holding both $F$ and $\theta = \theta(F)$ fixed as $n \to \infty$). Because $[0, 1]$ is compact and order-complete, $\liminf _ {n \to \infty} a _ {n} = \sup _ {m \ge 1}\inf _ {n \ge m} a _ {n} \in [0, 1]$ exists for every sequence $a _ {n} = ℙ _ {F}^{(n)}[\theta(F) \in C _ {n}] \in [0, 1]$, even when lattice discreteness causes finite-sample coverage probabilities to oscillate across $n$ without an ordinary limit (and coincides with $\lim _ {n \to \infty} ℙ _ {F}^{(n)}[\theta(F) \in C _ {n}]$ whenever the ordinary limit exists).

**Note.** Section 14.2 Definitions. Source passage: Ch_14/Ch_14.md, lines 29-29; manuscript p. 297.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition 14.5

**Depends on:** Definition 14.4

**Statement.**
**Definition 14.5** An $1-\alpha$ **asymptotic confidence interval** for $\theta$ is an interval estimator $C=[L, U]$ with asymptotic coverage probability $1-\alpha$.

**Note (addendum).** Mathematical completion: Implicitly assumes $\alpha \in (0, 1)$ and requires pointwise asymptotic coverage $\liminf _ {n \to \infty} ℙ _ {F}^{(n)}[\theta(F) \in C _ {n}] = 1 - \alpha$ at each fixed $F \in ℱ$ (`hansen_2022_econometrics :: Definition (7.13 asymptotic coverage probability)`). As in `Definition 14.3`, standard asymptotic theory (van der Vaart (1998, Section 23.1); Lehmann and Romano (2005, Section 11.2)) also defines conservative $\text{level-}(1 - \alpha)$ asymptotic confidence sets by $\liminf _ {n \to \infty} ℙ _ {F}^{(n)}[\theta(F) \in C _ {n}] \ge 1 - \alpha$: for instance, when $T _ {n} = (\widehat{\theta} _ {n} - \theta)/s(\widehat{\theta} _ {n}) \xrightarrow{d} \mathrm{N}(0, 1)$, both the default rule (14.1) at $\alpha = 0.05$ (limiting coverage $2\Phi(2) - 1 \approx 0.95450 \gt 0.95$) and the Student interval (14.3) with fixed degrees of freedom $r \gt 0$ (limiting coverage $2\Phi(q _ {1-\alpha/2}(r)) - 1 \gt 1 - \alpha$) are valid conservatively under $\ge 1 - \alpha$ rather than exact equality.

**Note.** Section 14.2 Definitions. Source passage: Ch_14/Ch_14.md, lines 31-31; manuscript p. 297.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

### Definition (14.3 default 95 percent interval)

**Depends on:** Definition 14.3, Definition 6.6, Definition 6.11

**Statement.**
Suppose we have a parameter $\theta$, an estimator $\widehat{\theta}$, and a standard error $s(\widehat{\theta})$. We describe three basic confidence intervals.

The default 95\% confidence interval for $\theta$ is the simple rule

$$
    C=[\widehat{\theta}-2 s(\widehat{\theta}), \quad \widehat{\theta}+2 s(\widehat{\theta})] . \qquad (14.1)
$$

This interval is centered at the parameter estimator $\widehat{\theta}$ and adds plus and minus twice the standard error.

**Note (addendum).** Mathematical completion: Well-posedness requires $s(\widehat{\theta}) \ge 0$ almost surely so $L \le U$. Under an asymptotically standard normal $t$-ratio $T _ {n} = (\widehat{\theta} _ {n} - \theta)/s(\widehat{\theta} _ {n}) \xrightarrow{d} \mathrm{N}(0, 1)$ with $ℙ[s(\widehat{\theta} _ {n}) \gt 0] \to 1$ (`Result (14.6 interval for an asymptotically normal t-ratio)`), the exact asymptotic coverage probability of (14.1) is $\Phi(2) - \Phi(-2) = 2\Phi(2) - 1 \approx 0.95450 \gt 0.95$ because $2 \gt Z _ {0.975} = \Phi^{-1}(0.975) \approx 1.95996$, making (14.1) slightly conservative asymptotically. In the exact finite-sample $\text{Student-}t _ {r}$ regime $T \sim t _ {r}$ (`hansen_2022_econometrics :: Theorem 5.10`), exact coverage of (14.1) is $2G _ {r}(2) - 1$, which satisfies $2G _ {r}(2) - 1 \ge 0.95$ if and only if $r \ge 61$ (since $2G _ {61}(2) - 1 \approx 0.95004 \gt 0.95 \gt 2G _ {60}(2) - 1 \approx 0.94997$ and $2G _ {59}(2) - 1 \approx 0.94989$).

**Note.** Section 14.3 Simple Confidence Intervals. Source passage: Ch_14/Ch_14.md, lines 35-43; manuscript p. 297.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (14.3 normal-based interval)

**Depends on:** Definition 14.1, Definition 14.3, Definition 6.11

**Statement.**
A normal-based $1-\alpha$ confidence interval is

$$
    C=\left[\widehat{\theta}-Z _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+Z _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.2)
$$

where $Z _ {1-\alpha / 2}$ is the $1-\alpha / 2$ quantile of the standard normal distribution.

**Note (addendum).** Mathematical completion: Well-posedness requires $\alpha \in (0, 1)$—so $1 - \alpha/2 \in (1/2, 1)$, and because $\Phi : ℝ \to (0, 1)$ is a strictly increasing $C^{\infty}$ bijection with $\Phi(0) = 1/2$ (`hansen_2022_econometrics :: Definition (5.2 standard normal distribution)`), $Z _ {1-\alpha/2} = \Phi^{-1}(1 - \alpha/2) \in (0, \infty)$ is uniquely defined, finite, and strictly positive (`hansen_2022_econometrics :: Definition (7.13 conventional asymptotic confidence interval)`)—together with $s(\widehat{\theta}) \ge 0$ almost surely so $L \le U$ (and $s(\widehat{\theta}) \gt 0$ almost surely for exact coverage when $T = (\widehat{\theta} - \theta)/s(\widehat{\theta}) \sim \mathrm{N}(0, 1)$, or $ℙ[s(\widehat{\theta} _ {n}) \gt 0] \to 1$ for asymptotic coverage). Moreover, for smooth studentized statistics admitting a first-order Edgeworth expansion $ℙ[T _ {n} \le x] = \Phi(x) + n^{-1/2}q _ {1}(x)\phi(x) + O(n^{-1})$ with even polynomial $q _ {1}(-x) = q _ {1}(x)$ (`Theorem 9.12`; Hall (1992, Theorem 2.2)), symmetric two-sided parity cancellation $(q _ {1}(c) - q _ {1}(-c))\phi(c) = 0$ eliminates the $O(n^{-1/2})$ skewness error in (14.2), yielding two-sided coverage error $ℙ[\theta \in C] = (1 - \alpha) + O(n^{-1})$ as compared to $O(n^{-1/2})$ for one-sided intervals (`Result (9.9 normal approximation errors for t-ratios)`; `hansen_2022_econometrics :: Result (7.19 one-sided and two-sided coverage errors)`; Hall (1992, Section 2.3)).

**Note.** Section 14.3 writes the interval around the estimator, with its standard error as the scale. Later in the section the book says that the interval is exact when the t-ratio has an exact standard normal distribution and an asymptotic approximation when the t-ratio is asymptotically standard normal. Section 14.3 Simple Confidence Intervals. Source passage: Ch_14/Ch_14.md, lines 45-51; manuscript p. 297.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

---

### Definition (14.3 Student-based interval)

**Depends on:** Definition 14.1, Definition 14.3, Definition 6.11

**Statement.**
A student-based $1-\alpha$ confidence interval is

$$
    C=\left[\widehat{\theta}-q _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+q _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.3)
$$

where $q _ {1-\alpha / 2}$ is the $1-\alpha / 2$ quantile of the student t distribution with some degree of freedom $r$.

**Note (addendum).** Mathematical completion: Well-posedness requires $\alpha \in (0, 1)$, real degrees of freedom $r \gt 0$ (so the $t _ {r}$ CDF $G _ {r} : ℝ \to (0, 1)$ is a strictly increasing $C^{\infty}$ bijection with $G _ {r}(0) = 1/2$ and $q _ {1-\alpha/2}(r) = G _ {r}^{-1}(1 - \alpha/2) \in (0, \infty)$; `hansen_2022_econometrics :: Definition (5.10 symmetric coefficient interval)`, `hansen_2022_econometrics :: Theorem 5.9`), and $s(\widehat{\theta}) \ge 0$ almost surely. Regarding the claim in Sections 14.3 and 14.9 that (14.3) remains valid when $T _ {n} = (\widehat{\theta} _ {n} - \theta)/s(\widehat{\theta} _ {n}) \xrightarrow{d} \mathrm{N}(0, 1)$ with $ℙ[s(\widehat{\theta} _ {n}) \gt 0] \to 1$: (1) if $r \gt 0$ is held fixed as $n \to \infty$, then $q _ {1-\alpha/2}(r) \gt Z _ {1-\alpha/2}$ implies $\lim _ {n\to\infty}ℙ[\theta \in C _ {n}] = 2\Phi(q _ {1-\alpha/2}(r)) - 1 \gt 1 - \alpha$ (conservative asymptotic validity $\ge 1 - \alpha$); (2) if $r = r _ {n} \to \infty$ with sample size (such as $r _ {n} = n - 1$ or $n - k$), representing $t _ {r _ {n}} = Z/\sqrt{Q _ {r _ {n}}/r _ {n}}$ (`Theorem 5.20`) with independent $Z \sim \mathrm{N}(0, 1)$ and $Q _ {r _ {n}} \sim \chi^{2} _ {r _ {n}} = \mathop{\mathrm{Gamma}}\nolimits(r _ {n}/2, 1/2)$ (`Result (3.17 gamma special cases and rescaling)`) gives $𝔼[Q _ {r _ {n}}/r _ {n}] = 1$ and $\mathop{\mathrm{var}}\nolimits[Q _ {r _ {n}}/r _ {n}] = 2/r _ {n} \to 0$, so $Q _ {r _ {n}}/r _ {n} \xrightarrow{p} 1$ by Chebyshev's inequality and $t _ {r _ {n}} \xrightarrow{d} \mathrm{N}(0, 1)$ by `Theorem 7.7` and part 3 of `Theorem 8.7`; quantile convergence for continuous strictly increasing limit CDFs (van der Vaart (1998, Lemma 21.2)) then yields $c _ {n} := q _ {1-\alpha/2}(r _ {n}) \to Z _ {1-\alpha/2}$, and because $\Phi$ is continuous everywhere on $ℝ$, Pólya's uniform CDF convergence theorem (van der Vaart (1998, Lemma 2.11)) gives $\sup _ {x \in ℝ}\vert ℙ[\vert T _ {n}\vert \le x] - (2\Phi(x) - 1)\mathbb{1}\lbrace x \ge 0\rbrace\vert \to 0$, hence $ℙ[\vert T _ {n}\vert \le c _ {n}] = (2\Phi(c _ {n}) - 1) + o(1) \to 2\Phi(Z _ {1-\alpha/2}) - 1 = 1 - \alpha$ (`Definition 14.5`).

**Note.** The estimator and its standard error are those introduced at the start of Section 14.3. Later in the section the book says that the interval is exact when the t-ratio has an exact Student t distribution. Section 14.3 Simple Confidence Intervals. Source passage: Ch_14/Ch_14.md, lines 53-59; manuscript p. 297.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

---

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

---

### Result (14.5 asymptotic interval for a sample mean)

**Depends on:** Definition (14.3 normal-based interval), Definition 14.5, Theorem 8.3

**Regime.** Sampling from F with finite variance, using the sample mean and its estimated standard error.

**Delivers.** Coverage of the normal-based sample-mean interval converges to the nominal level.

**Statement.**
Let $X \sim F$ with mean $\mu$, variance $\sigma^{2}$ with estimators $\widehat{\mu}=\bar{X} _ {n}$ for $\mu$ and $s^{2}$ for $\sigma^{2}$. The standard error for $\widehat{\mu}$ is $s(\widehat{\mu})=s / n^{1 / 2}$. The interval (14.2) equals

$$
    C=\left[\widehat{\mu}-Z _ {1-\alpha / 2} s / n^{1 / 2}, \quad \widehat{\mu}+Z _ {1-\alpha / 2} s / n^{1 / 2}\right] .
$$

Thus the interval $C$ is a $1-\alpha$ asymptotic confidence interval.

**Referenced equations:**

$$
    C=\left[\widehat{\theta}-Z _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+Z _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.2)
$$

**Proof.**
Using the same steps as in the previous section, the coverage probability is

$$
    \begin{aligned}
    ℙ[\mu \in C] & =ℙ\left[\widehat{\mu}-Z _ {1-\alpha / 2} s / n^{1 / 2} \leq \mu \leq \widehat{\mu}+Z _ {1-\alpha / 2} s / n^{1 / 2}\right] \cr
    & =ℙ\left[-Z _ {1-\alpha / 2} s / n^{1 / 2} \leq \mu-\widehat{\mu} \leq Z _ {1-\alpha / 2} s / n^{1 / 2}\right] \cr
    & =ℙ\left[Z _ {1-\alpha / 2} s / n^{1 / 2} \geq \widehat{\mu}-\mu \geq-Z _ {1-\alpha / 2} s / n^{1 / 2}\right] \cr
    & =ℙ\left[-Z _ {1-\alpha / 2} s / n^{1 / 2} \leq \widehat{\mu}-\mu \leq Z _ {1-\alpha / 2} s / n^{1 / 2}\right] \cr
    & =ℙ\left[Z _ {\alpha / 2} \leq T \leq Z _ {1-\alpha / 2}\right] \cr
    & =G _ {n}\left(Z _ {1-\alpha / 2} \mid F\right)-G _ {n}\left(Z _ {\alpha / 2} \mid F\right) .
    \end{aligned}
$$

Here, $G _ {n}(x \mid F)$ is the sampling distribution of $T$.

By the central limit theorem, for any $F$ with a finite variance, $G _ {n}(x \mid F) \longrightarrow \Phi(x)$. Thus

$$
    \begin{aligned}
    ℙ[\mu \in C] & =G _ {n}\left(Z _ {1-\alpha / 2} \mid F\right)-G _ {n}\left(Z _ {\alpha / 2} \mid F\right) \cr
    & \rightarrow \Phi\left(Z _ {1-\alpha / 2}\right)-\Phi\left(Z _ {\alpha / 2}\right) \cr
    & =1-\frac{\alpha}{2}-\frac{\alpha}{2}=1-\alpha .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Both the statement and the proof omit essential hypotheses and steps (`hansen_2022_econometrics :: Theorem 7.12` specialized to $k = 1$; van der Vaart (1998, Example 2.10)): (1) *Complete hypotheses*: Assume $X _ {1}, \dots, X _ {n}$ are i.i.d. from $F$ with $n \ge 2$, $\alpha \in (0, 1)$, and strictly positive finite variance $0 \lt \sigma^{2} = \mathop{\mathrm{var}}\nolimits _ {F}[X] \lt \infty$. Counterexample when $\sigma^{2} = 0$: if $X _ {i} = \mu$ almost surely (finite variance ${0}$), then $s = 0$ almost surely, $T = 0/0$ is undefined, and $C = [\mu, \mu]$ has coverage $1 \ne 1 - \alpha$ for all $n$. (2) *Guarding* $\lbrace s = 0\rbrace$ *in finite samples*: When $F$ has atoms (e.g., $\mathop{\mathrm{Bernoulli}}\nolimits(1/2){}$), $ℙ _ {F}[s = 0] = 2^{-(n-1)} \gt 0$ at every finite $n \ge 2$, and on $\lbrace s = 0\rbrace \cap \lbrace\widehat{\mu} \ne \mu\rbrace$ the event $\lbrace\mu \in C\rbrace$ fails while $T$ divides by zero, so the fourth-to-fifth line equality in the first display holds only on $\lbrace s \gt 0\rbrace$. Because $0 \lt \sigma^{2} \lt \infty$, `Theorem 7.4` and `Theorem 7.7` yield $s^{2} = \frac{n}{n-1}(\frac{1}{n}\sum _ {i=1}^{n}(X _ {i} - \mu)^{2} - (\bar{X} _ {n} - \mu)^{2}) \xrightarrow{p} \sigma^{2} \gt 0$, so $s \xrightarrow{p} \sigma \gt 0$ and $ℙ _ {F}[s = 0] \to 0$; setting $T = 0$ on $\lbrace s = 0\rbrace$ gives $\vert ℙ _ {F}[\mu \in C] - ℙ _ {F}[Z _ {\alpha/2} \le T \le Z _ {1-\alpha/2}]\vert \le ℙ _ {F}[s = 0] \to 0$. (3) *Studentization via Slutsky*: The Lindeberg–Lévy CLT (`Theorem 8.3`) gives $\sqrt{n}(\bar{X} _ {n} - \mu) \xrightarrow{d} \mathrm{N}(0, \sigma^{2})$, and combining this with $s \xrightarrow{p} \sigma \gt 0$ via part 3 of Slutsky's theorem (`Theorem 8.7`; van der Vaart (1998, Lemma 2.8)) yields $T = \sqrt{n}(\bar{X} _ {n} - \mu)/s \xrightarrow{d} \mathrm{N}(0, 1)$. (4) *Lower-endpoint atom in* $G _ {n}$ *and higher-order error*: For a general CDF $G _ {n}(x \mid F) = ℙ _ {F}[T \le x]$, $ℙ _ {F}[Z _ {\alpha/2} \le T \le Z _ {1-\alpha/2}] = G _ {n}(Z _ {1-\alpha/2} \mid F) - G _ {n}(Z _ {\alpha/2} \mid F) + ℙ _ {F}[T = Z _ {\alpha/2}]$. By Portmanteau CDF convergence at continuity points (`Definition 8.1`; van der Vaart (1998, Lemma 2.2)), continuity of $\Phi$ on $ℝ$ implies that for every ${\varepsilon \gt 0}$, $\limsup _ {n\to\infty}ℙ _ {F}[T = Z _ {\alpha/2}] \le \lim _ {n\to\infty}[G _ {n}(Z _ {\alpha/2} \mid F) - G _ {n}(Z _ {\alpha/2} - \varepsilon \mid F)] = \Phi(Z _ {\alpha/2}) - \Phi(Z _ {\alpha/2} - \varepsilon) \to 0$ as ${\varepsilon \downarrow 0}$, proving $\lim _ {n\to\infty}ℙ _ {F}[\mu \in C] = \Phi(Z _ {1-\alpha/2}) - \Phi(Z _ {\alpha/2}) = 1 - \alpha$. (Under $F$ satisfying Hall's Cramér condition (2.54) on $(X, X^{2})$ (e.g., $X$ absolutely continuous) with $𝔼 _ {F}[X^{6}] \lt \infty$, skewness $\gamma = 𝔼 _ {F}[(X - \mu)^{3}]/\sigma^{3}$, and excess kurtosis $\kappa = 𝔼 _ {F}[(X - \mu)^{4}]/\sigma^{4} - 3$, Hall (1992, Section 2.6) gives (as does `Theorem 9.12` under its stronger moment conditions) the exact second-order coverage expansion $ℙ _ {F}[\mu \in C] = 1 - \alpha + 2n^{-1}q _ {2}(Z _ {1-\alpha/2})\phi(Z _ {1-\alpha/2}) + o(n^{-1})$ with $q _ {2}(z) = z\lbrace\frac{1}{12}\kappa(z^{2} - 3) - \frac{1}{18}\gamma^{2}(z^{4} + 2z^{2} - 3) - \frac{1}{4}(z^{2} + 1)\rbrace$ (Hall's last term $-\frac{1}{4}(z^{2} + 3)$ is for $\hat{\sigma}^{2} = n^{-1}\sum _ {i=1}^{n}(X _ {i} - \bar{X} _ {n})^{2}$; the book's $s^{2}$ divides by $n - 1$, so the interval's studentized statistic is Hall's times $\sqrt{(n - 1)/n}$, which adds $z/2$ inside the braces), whereas symmetric $\text{percentile-}t$ bootstrap intervals achieve $O(n^{-2})$ two-sided coverage error; `hansen_2022_econometrics :: Theorem 10.15`.)

**Note.** Section 14.5 first rewrites coverage as a probability for the t-ratio, then takes the normal limit. T is the sample mean centered at its true mean and divided by its estimated standard error, as in Section 14.4. Phi is the standard normal CDF. Section 14.5 Confidence Intervals for the Sample Mean under non-Normal Sampling. Source passage: Ch_14/Ch_14.md, lines 129-133, 160-160; proof lines 135-158; manuscript p. 298.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch14/ExactAndAsymptoticIntervals.lean#L267-L475)

---

### Result (14.6 interval for an asymptotically normal t-ratio)

**Depends on:** Definition (14.3 normal-based interval), Definition 14.5

**Regime.** The estimator centered at the true parameter and divided by its standard error converges in distribution to the standard normal. No separate moment condition is stated.

**Delivers.** Coverage of the normal-based parameter interval converges to the nominal level.

**Statement.**
Suppose we have a parameter $\theta$, an estimator $\widehat{\theta}$, and a standard error $s(\widehat{\theta})$. Assume that they satisfy a central limit theorem

$$
    T=\frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} \xrightarrow[d]{ } \mathrm{N}(0,1) \text {. }
$$

The interval (14.2) equals

$$
    C=\left[\widehat{\theta}-Z _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+Z _ {1-\alpha / 2} s(\widehat{\theta})\right] .
$$

This shows that the interval $C$ is a $1-\alpha$ asymptotic confidence interval.

**Referenced equations:**

$$
    C=\left[\widehat{\theta}-Z _ {1-\alpha / 2} s(\widehat{\theta}), \quad \widehat{\theta}+Z _ {1-\alpha / 2} s(\widehat{\theta})\right] \qquad (14.2)
$$

**Proof.**
Using the same steps as in the previous sections, the coverage probability is

$$
    \begin{aligned}
    ℙ[\theta \in C] & =ℙ\left[\widehat{\theta}-Z _ {1-\alpha / 2} s(\widehat{\theta}) \leq \theta \leq \widehat{\theta}+Z _ {1-\alpha / 2} s(\widehat{\theta})\right] \cr
    & =ℙ\left[-Z _ {1-\alpha / 2} \leq \frac{\widehat{\theta}-\theta}{s(\widehat{\theta})} \leq Z _ {1-\alpha / 2}\right] \cr
    & =ℙ\left[Z _ {\alpha / 2} \leq T \leq Z _ {1-\alpha / 2}\right] \cr
    & =G _ {n}\left(Z _ {1-\alpha / 2} \mid F\right)-G _ {n}\left(Z _ {\alpha / 2} \mid F\right) \cr
    & \rightarrow \Phi\left(Z _ {1-\alpha / 2}\right)-\Phi\left(Z _ {\alpha / 2}\right) \cr
    & =1-\frac{\alpha}{2}-\frac{\alpha}{2}=1-\alpha .
    \end{aligned}
$$

In the fourth line, $G _ {n}(x \mid F)$ is the sampling distribution of $T$.

**Note (addendum).** Mathematical completion: Complete hypotheses, proof steps, and nonlinear scope (`hansen_2022_econometrics :: Theorem 7.11`; `hansen_2022_econometrics :: Theorem 7.12`; `hansen_2022_econometrics :: Result (7.12 distribution of the absolute standard normal)`): (1) *Indispensable positivity hypothesis* $ℙ[s(\widehat{\theta} _ {n}) \gt 0] \to 1$: Assume $\alpha \in (0, 1)$ and measurable statistics $(\widehat{\theta} _ {n}, s(\widehat{\theta} _ {n}))$ satisfying $T _ {n} = (\widehat{\theta} _ {n} - \theta)/s(\widehat{\theta} _ {n}) \xrightarrow{d} \mathrm{N}(0, 1)$ *and* $ℙ[s(\widehat{\theta} _ {n}) \gt 0] \to 1$ as $n \to \infty$. Notice that $T _ {n} \xrightarrow{d} \mathrm{N}(0, 1)$ alone does *not* imply $ℙ[s(\widehat{\theta} _ {n}) \gt 0] \to 1$: if $\sqrt{n}(\widehat{\theta} _ {n} - \theta) \xrightarrow{d} \mathrm{N}(0, 1)$ and one sets $s(\widehat{\theta} _ {n}) := -n^{-1/2} \lt 0$, then $T _ {n} \xrightarrow{d} -\mathrm{N}(0, 1) \stackrel{d}{=} \mathrm{N}(0, 1)$ still holds, yet $L _ {n} \gt U _ {n}$ so $C _ {n} = [L _ {n}, U _ {n}] = \varnothing$ has coverage $0 \ne 1 - \alpha$! Under $ℙ[s(\widehat{\theta} _ {n}) \gt 0] \to 1$, on $A _ {n} := \lbrace s(\widehat{\theta} _ {n}) \gt 0\rbrace$ dividing by $s(\widehat{\theta} _ {n}) \gt 0$ preserves inequalities and gives $\vert ℙ[\theta \in C _ {n}] - ℙ[Z _ {\alpha/2} \le T _ {n} \le Z _ {1-\alpha/2}]\vert \le ℙ[A _ {n}^{c}] \to 0$. (2) *Portmanteau continuity at* $\pm Z _ {1-\alpha/2}$: The fourth line writes $ℙ[Z _ {\alpha/2} \le T _ {n} \le Z _ {1-\alpha/2}] = G _ {n}(Z _ {1-\alpha/2} \mid F) - G _ {n}(Z _ {\alpha/2} \mid F)$, omitting $+ℙ[T _ {n} = Z _ {\alpha/2}]$ when $G _ {n}$ jumps at $Z _ {\alpha/2}$. Passing to the limit $\Phi(Z _ {1-\alpha/2}) - \Phi(Z _ {\alpha/2}) = 1 - \alpha$ holds by `Definition 8.1` and van der Vaart (1998, Lemma 2.2) because $\mathrm{N}(0, 1)$ has zero boundary mass $ℙ[\mathrm{N}(0, 1) \in \lbrace Z _ {\alpha/2}, Z _ {1-\alpha/2}\rbrace] = 0$ (so $ℙ[T _ {n} = Z _ {\alpha/2}] \to 0$; for a limit $\xi$ with an atom at $c$, $T _ {n} = c + 1/n \xrightarrow{d} c$ has $ℙ[T _ {n} \le c] = 0 \not\to 1$). (3) *Delta-method parameters and breakdown at singularities*: For smooth functions $\theta = g(\beta)$ of an estimator $\sqrt{n}(\widehat{\beta} _ {n} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑽)$ with $\widehat{𝑽} _ {n} \xrightarrow{p} 𝑽$, `Theorem 8.8`, `Theorem 8.7`, and van der Vaart (1998, Theorem 3.1) validate (14.2) with $\widehat{\theta} _ {n} = g(\widehat{\beta} _ {n})$ and $s(\widehat{\theta} _ {n}) = n^{-1/2}\sqrt{\nabla g(\widehat{\beta} _ {n})'\widehat{𝑽} _ {n}\nabla g(\widehat{\beta} _ {n})}$ whenever $g$ is continuously differentiable near $\beta$ with $\nabla g(\beta)'𝑽\nabla g(\beta) \gt 0$ (`hansen_2022_econometrics :: Theorem 9.1`), whereas (14.2) fails asymptotic nominal coverage if $\nabla g(\beta) = 0$ (producing a second-order $\chi^{2}$ mixture limit; van der Vaart (1998, Example 3.7)) or if $g$ is only directionally differentiable at $\beta$, such as $g(\beta) = \max(\beta, 0)$ at $\beta = 0$ (Fang and Santos (2019, Theorem 2.1)).

**Note.** The calculation between the interval formula and the concluding sentence uses the CDF of the t-ratio and its standard normal limit, whose CDF is denoted by Phi. Section 14.6 Confidence Intervals for Estimated Parameters. Source passage: Ch_14/Ch_14.md, lines 164-174, 191-191; proof lines 176-189; manuscript p. 299.

**Note (references).** (1) Fang, Z. and Santos, A. (2019). "Inference on Directionally Differentiable Functions." Review of Economic Studies 86(1), 377–412. · [DOI 10.1093/restud/rdy049](https://doi.org/10.1093/restud/rdy049) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch14/ExactAndAsymptoticIntervals.lean#L157-L265)

---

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

---

### Definition (14.8 test inversion)

**Depends on:** Definition 14.1, Definition 13.1, Definition 13.2

**Statement.**
It turns out that a universally appropriate way to construct a confidence interval is by **test inversion**. The essential idea is to select a sensible test statistic and find the collection of parameter values which are not rejected by the hypothesis test. This produces a set which typically satisfies the properties of a confidence interval.

For a parameter $\theta \in \Theta$ let $T(\theta)$ be a test statistic and $c$ a critical value with the property that to test $ℍ _ {0}: \theta=\theta _ {0}$ against $ℍ _ {1}: \theta \neq \theta _ {0}$ at level $\alpha$ we reject if $T\left(\theta _ {0}\right)\gt c$. Define the set

$$
    C=\lbrace\theta \in \Theta: T(\theta) \leq c\rbrace . \qquad (14.4)
$$

The set $C$ is the set of parameters $\theta$ which are “accepted” by the test “reject if $T(\theta)\gt c$”. The complement of $C$ is the set of parameters which are “rejected” by the same test. This set $C$ is a sensible choice for an interval estimator if the test $T(\theta)$ is a sensible test statistic.

**Note (addendum).** Mathematical completion: Formal Neyman (1937) duality (`hansen_2022_econometrics :: Definition (9.19 test statistic inversion)`; Lehmann and Romano (2005, Theorem 3.5.1); Hall (1992, Section 3.12)): (1) *Confidence set vs. interval geometry*: Allowing a parameter-dependent critical value $c(\theta)$, the inverted acceptance region $C(\omega) = \lbrace\theta \in \Theta : T(\theta, \omega) \le c(\theta)\rbrace$ is in general a random confidence *set* in $\Theta$ (`hansen_2022_econometrics :: Definition (7.13 set estimator)`) rather than a bounded closed interval $[L, U]$ as in `Definition 14.1`: depending on $\theta \mapsto T(\theta, \omega) - c(\theta)$, $C(\omega)$ may be empty, disconnected, all of $\Theta$, or a union of unbounded rays (for example, Fieller's (1954) ratio-parameter inversion set in `hansen_2022_econometrics :: Example (9.19 confidence set for a ratio)`; indeed, whenever a parameter is weakly identified on $ℱ$, Gleser and Hwang (1987, Theorem 1) and Dufour (1997, Theorem 3.1) prove that every confidence set with uniform coverage $1 - \alpha \gt 0$ must have infinite Lebesgue measure with positive probability). When $\Theta \subseteq ℝ$ is an interval and $c$ is constant, $C(\omega)$ is guaranteed to be an interval if $\theta \mapsto T(\theta, \omega)$ is quasiconvex on $\Theta$, and a non-empty compact interval $[L(\omega), U(\omega)]$ if $\theta \mapsto T(\theta, \omega)$ is in addition lower semicontinuous on $ℝ$ (extended by $+\infty$ outside $\Theta$) and coercive ($\lim _ {\vert\theta\vert \to \infty} T(\theta, \omega) = +\infty$) with $\inf _ {\theta \in \Theta} T(\theta, \omega) \le c$. (2) *Sectionwise measurability*: Evaluating coverage $ℙ _ {F}[\theta(F) \in C]$ at any fixed $F \in ℱ$ uses the exact samplewise event identity $\lbrace\omega : \theta _ {0} \in C(\omega)\rbrace = \lbrace\omega : T(\theta _ {0}, \omega) \le c(\theta _ {0})\rbrace$ at $\theta _ {0} = \theta(F)$, which requires only sample-space Borel measurability of $\omega \mapsto T(\theta _ {0}, \omega)$ for each fixed $\theta _ {0} \in \Theta$ (without requiring joint $(\theta, \omega)$-measurability or measurable selection of endpoints).

**Note.** Section 14.8 Confidence Intervals by Test Inversion. Source passage: Ch_14/Ch_14.md, lines 228-236; manuscript p. 300.

**Note (references).** (1) Dufour, Jean-Marie (1997): “Some impossibility theorems in econometrics with applications to structural and dynamic models,” *Econometrica*, 65, 1365-1387. · [DOI 10.2307/2171740](https://doi.org/10.2307/2171740) (2) Fieller, Edgar C. (1954): “Some problems in interval estimation,” *Journal of the Royal Statistical Society: Series B*, 16, 175-185. · [DOI 10.1111/j.2517-6161.1954.tb00159.x](https://doi.org/10.1111/j.2517-6161.1954.tb00159.x) (3) Gleser, Leon Jay and Jiunn Tzon Hwang (1987): “The nonexistence of 100(1 − α)% confidence sets of finite expected diameter in errors-in-variables and related models,” *The Annals of Statistics*, 15, 1351-1362. · [DOI 10.1214/aos/1176350597](https://doi.org/10.1214/aos/1176350597) (4) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (5) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (6) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X) (7) Neyman, Jerzy (1937): “Outline of a theory of statistical estimation based on the classical theory of probability,” *Philosophical Transactions of the Royal Society of London, Series A*, 236, 333-380. · [DOI 10.1098/rsta.1937.0005](https://doi.org/10.1098/rsta.1937.0005)

---

[Next part](part_02.md)
