[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.1

**Depends on:** Result (16.9 joint posterior of mean and precision)

**Regime.** Independent normal sampling with fixed prior parameters in the Bayes mean estimator of Section 16.9.

**Delivers.** Expectation, bias, variance and exact normal sampling law of the Bayes mean estimator, as printed.

**Statement.**
**Theorem 16.1** In the normal sampling model

1. $𝔼\left[\widehat{\mu} _ {\text {Bayes }}\right]=\frac{n \mu+\lambda \bar{\mu}}{n+\lambda}$.
2. $\mathop{\mathrm{bias}}\nolimits\left[\widehat{\mu} _ {\text {Bayes }}\right]=\frac{\lambda}{n+\lambda}(\bar{\mu}-\mu)$.
3. $\mathop{\mathrm{var}}\nolimits\left[\widehat{\mu} _ {\text {Bayes }}\right]=\frac{\sigma^{2}}{n+\lambda}$.
4. $\widehat{\mu} _ {\text {Bayes }} \sim \mathrm{N}\left(\frac{n \mu+\lambda \bar{\mu}}{n+\lambda}, \frac{\sigma^{2}}{n+\lambda}\right)$.

**Proof.** Not proved in source.

**Note (addendum).** Parts 3 and 4 print sampling variance $\sigma^2/(n+\lambda)$. For $\widehat{\mu} _ {\mathrm{Bayes}}=(n\bar{X} _ n+\lambda\bar{\mu})/(n+\lambda)$ with fixed prior parameters, the frequentist sampling variance is $(n/(n+\lambda))^2(\sigma^2/n)=n\sigma^2/(n+\lambda)^2$.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 16.1 and exact MSE comparison): Let $X _ {1}, \dots, X _ {n} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(\mu, \sigma^{2})$ with $n \ge 1$, fixed true parameters $\mu \in ℝ$ and $\sigma^{2} \gt 0$, and fixed deterministic prior constants $\bar{\mu} \in ℝ$ and ${\lambda \ge 0}$ (so $n + \lambda \gt 0$). By `Theorem 6.11` (or `Theorem 2.5` and `Theorem 4.10`), $\bar{X} _ {n} = n^{-1}\sum _ {i=1}^{n} X _ {i} \sim \mathrm{N}(\mu, \sigma^{2}/n)$ with $𝔼[\bar{X} _ {n}] = \mu$ and $\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}] = \sigma^{2}/n$. Writing $\widehat{\mu} _ {\mathrm{Bayes}} = a\bar{X} _ {n} + b$ with $a = n/(n + \lambda) \gt 0$ and $b = \lambda\bar{\mu}/(n + \lambda)$: (1) `Theorem 2.5` gives $𝔼[\widehat{\mu} _ {\mathrm{Bayes}}] = a\mu + b = \frac{n\mu + \lambda\bar{\mu}}{n + \lambda}$; (2) $\mathop{\mathrm{bias}}\nolimits[\widehat{\mu} _ {\mathrm{Bayes}}] = 𝔼[\widehat{\mu} _ {\mathrm{Bayes}}] - \mu = \frac{n\mu + \lambda\bar{\mu} - (n + \lambda)\mu}{n + \lambda} = \frac{\lambda}{n + \lambda}(\bar{\mu} - \mu)$; (3) by `Theorem 2.7` ($\mathop{\mathrm{var}}\nolimits[a\bar{X} _ {n} + b] = a^{2}\mathop{\mathrm{var}}\nolimits[\bar{X} _ {n}]$), the exact frequentist sampling variance (correcting the printed slip $\sigma^{2}/(n + \lambda)$ in part 3; `Note (printed slip)`) is $\mathop{\mathrm{var}}\nolimits[\widehat{\mu} _ {\mathrm{Bayes}}] = (\frac{n}{n + \lambda})^{2}\frac{\sigma^{2}}{n} = \frac{n\sigma^{2}}{(n + \lambda)^{2}}$ (whereas the printed $\sigma^{2}/(n + \lambda)$ equals both the $\text{known-}\sigma^{2}$ posterior variance $\mathop{\mathrm{var}}\nolimits[\mu \mid X]$ under $\mu \sim \mathrm{N}(\bar{\mu}, \sigma^{2}/\lambda)$ in `Result (16.9 mean with known precision)` and the integrated Bayes risk $𝔼 _ {\pi}[\mathop{\mathrm{mse}}\nolimits[\widehat{\mu} _ {\mathrm{Bayes}}]] = \frac{n\sigma^{2} + \lambda^{2}(\sigma^{2}/\lambda)}{(n + \lambda)^{2}} = \frac{\sigma^{2}}{n + \lambda}$!); and (4) since an affine image with $a \ne 0$ of a normal random variable is normal (`Theorem 5.15`), $\widehat{\mu} _ {\mathrm{Bayes}} \sim \mathrm{N}(\frac{n\mu + \lambda\bar{\mu}}{n + \lambda}, \frac{n\sigma^{2}}{(n + \lambda)^{2}})$. Furthermore, by `Theorem 6.5`, for ${\lambda \gt 0}$ the frequentist MSE is $\mathop{\mathrm{mse}}\nolimits[\widehat{\mu} _ {\mathrm{Bayes}}] = \frac{n\sigma^{2} + \lambda^{2}(\bar{\mu} - \mu)^{2}}{(n + \lambda)^{2}}$, which strictly beats $\mathop{\mathrm{mse}}\nolimits[\bar{X} _ {n}] = \frac{\sigma^{2}}{n}$ if and only if $\vert\bar{\mu} - \mu\vert \lt \sigma\sqrt{\frac{2n + \lambda}{n\lambda}}$, and, when $\bar{\mu} \ne \mu$, is uniquely minimized over ${\lambda \ge 0}$ at the oracle shrinkage weight $w _ {0} = \frac{\lambda _ {0}}{n + \lambda _ {0}}$ with $\lambda _ {0} = \frac{\sigma^{2}}{(\bar{\mu} - \mu)^{2}}$ (matching `Theorem 15.2` for $K = 1$, companion `hansen_2022_econometrics :: Result (28.19 bias variance and WMSE of linear shrinkage estimator)`, and `hansen_2022_econometrics :: Result (29.6 conditional bias and variance of ridge)`).

**Note.** The estimator is $\widehat{\mu} _ {\mathrm{Bayes}}=(n\bar{X} _ n+\lambda\bar{\mu})/(n+\lambda)$, displayed immediately before the theorem in Section 16.12. Section 16.12 Sampling Properties in the Normal Model. Source passage: Ch_16/Ch_16.md, lines 582-587; manuscript p. 331.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/HPDModelSelectionAndSampling.lean#L218-L281)
