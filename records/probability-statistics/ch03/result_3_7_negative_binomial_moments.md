[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.7 negative binomial moments)

**Depends on:** Definition (3.7 negative binomial distribution)

**Regime.** One negative binomial count with $0\lt p\lt1$ and $r\gt0$.

**Delivers.** Mean and variance.

**Statement.**
The distribution has two parameters, so the mean and variance are freely varying.

$$
    \begin{aligned}
    𝔼[X] & =\frac{p r}{1-p} \cr
    \mathop{\mathrm{var}}\nolimits[X] & =\frac{p r}{(1-p)^{2}} .
    \end{aligned}
$$

**Proof.** Not proved in source.

**Note (addendum).** The text describes the mean and variance as freely varying. The displayed variance is the displayed mean divided by ${1}-p$, so it must exceed the mean for the parameter range given.

**Note (addendum).** Mathematical completion (omitted proof of negative binomial moments, MGF, and convolution): For $r \gt 0$ and $0 \lt p \lt 1$, part 2 of Theorem A.28 gives $x\frac{\Gamma(x+r)}{x!\thinspace\Gamma(r)} = r\frac{\Gamma((x-1)+(r+1))}{(x-1)!\thinspace\Gamma(r+1)}$ for $x \ge 1$. Summing this nonnegative series (Bass (2024, Proposition 7.6)) and applying PMF normalization at $(r+1, p)$ yields $𝔼[X] = \frac{pr}{1-p}\sum _ {j=0}^{\infty} \binom{j+r}{j}p^{j}(1-p)^{r+1} = \frac{pr}{1-p}$. Likewise, $x(x-1)\frac{\Gamma(x+r)}{x!\thinspace\Gamma(r)} = r(r+1)\binom{(x-2)+r+1}{x-2}$ for $x \ge 2$ gives $𝔼[X(X-1)] = \frac{p^{2}r(r+1)}{(1-p)^{2}}$, whence $\mathop{\mathrm{var}}\nolimits[X] = \frac{p^{2}r(r+1)}{(1-p)^{2}} + \frac{pr}{1-p} - \frac{p^{2}r^{2}}{(1-p)^{2}} = \frac{pr}{(1-p)^{2}}$ (equivalently, under the Poisson–Gamma mixture $X \mid \Lambda \sim \mathop{\mathrm{Poisson}}\nolimits(\Lambda)$ with $\Lambda \sim \mathop{\mathrm{gamma}}\nolimits(r, \frac{1-p}{p})$, Theorem 4.13 and Theorem 4.14 give $𝔼[X] = 𝔼[\Lambda] = \frac{pr}{1-p}$ and $\mathop{\mathrm{var}}\nolimits[X] = 𝔼[\Lambda] + \mathop{\mathrm{var}}\nolimits[\Lambda] = \frac{pr}{1-p} + \frac{p^{2}r}{(1-p)^{2}} = \frac{pr}{(1-p)^{2}}$, attaining every overdispersed pair $(\mu, \sigma^{2})$ with $\sigma^{2} \gt \mu \gt 0$ uniquely via $p = 1 - \mu/\sigma^{2} \in (0, 1)$ and $r = \mu^{2}/(\sigma^{2} - \mu) \gt 0$, cf. companion `hansen_2022_econometrics :: Definition (26.11 negative binomial regression model)`). By Definition 2.21, $M _ {X}(t) = \sum _ {x=0}^{\infty} \binom{x+r-1}{x}(pe^{t})^{x}(1-p)^{r}$ converges if and only if $pe^{t} \lt 1$, i.e., $t \lt -\log p$, where $M _ {X}(t) = \left(\frac{1-p}{1-pe^{t}}\right)^{r}$, whereas for $t \ge -\log p$ ($pe^{t} \ge 1$), Stirling's Approximation (part 8 of Theorem A.28) gives $\frac{\Gamma(x+r)}{x!\thinspace\Gamma(r)} \sim \frac{x^{r-1}}{\Gamma(r)}$ as $x \to \infty$ and $\sum _ {x=1}^{\infty} x^{r-1} = +\infty$ for every $r \gt 0$, forcing $M _ {X}(t) = +\infty$; on $t \lt -\log p$, `Result (2.23 MGF characterizes the distribution)` shows independent $\mathop{\mathrm{NegBin}}\nolimits(r _ {1}, p)$ and $\mathop{\mathrm{NegBin}}\nolimits(r _ {2}, p)$ variables sum to $\mathop{\mathrm{NegBin}}\nolimits(r _ {1} + r _ {2}, p)$.

**Note.** Section 3.7 Negative Binomial Distribution. Source passage: Ch_03/Ch_03.md, lines 166-173; manuscript p. 59.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/DiscreteLaws.lean#L530-L572). Also: [`result_3_7_negative_binomial_moments_hasLaw`](../../../lean/Hansen_PSE/Ch03/DiscreteLaws.lean#L574-L582)
