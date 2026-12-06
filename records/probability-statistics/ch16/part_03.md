[Probability and Statistics: records](../README.md) / [`ch16`](../ch16.md) / part 3 of 3

### Definition (16.11 prior odds and Bayes Factor)

**Depends on:** Definition (16.11 posterior model probability)

**Statement.**
We use the following terms. The **prior odds** for $ℍ _ {2}$ versus $ℍ _ {1}$ are $\pi _ {2} / \pi _ {1}$. The **posterior odds** for $ℍ _ {2}$ versus $ℍ _ {1}$ are $\pi _ {2}(X) / \pi _ {1}(X)$. The **Bayes Factor** for $ℍ _ {2}$ versus $ℍ _ {1}$ is $m _ {2}(X) / m _ {1}(X)$.

**Note (addendum).** Mathematical completion: Well-defined finite ratios require $\pi _ {1} \gt 0$ for the prior odds $\pi _ {2}/\pi _ {1}$, $0 \lt m _ {1}(X) \lt \infty$ and $m _ {2}(X) \lt \infty$ for the Bayes factor $\mathrm{BF} _ {21}(X) := m _ {2}(X)/m _ {1}(X)$, and $0 \lt \sum _ {i=1}^{J} \pi _ {i}m _ {i}(X) \lt \infty$ (automatic for $J = 2$ when $\pi _ {1} + \pi _ {2} = 1$ under the preceding conditions) so $\pi _ {1}(X) \gt 0$ and $\pi _ {2}(X)/\pi _ {1}(X) = (\pi _ {2}/\pi _ {1})\mathrm{BF} _ {21}(X)$. Crucially, Bayes factors exhibit the **Bartlett-Lindley paradox** (Lindley (1957); Bartlett (1957); companion `hansen_2022_econometrics :: Result (28.3 BIC as approximate Bayes model selection)`) when testing a sharp point null $ℍ _ {1} : \mu = \mu _ {0}$ against a composite alternative $ℍ _ {2} : \mu \sim \mathrm{N}(\mu _ {0}, \bar{\nu}^{-1})$ ($\bar{\nu} \gt 0$) under $X _ {1}, \dots, X _ {n} \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(\mu, \nu^{-1})$ with known precision ${\nu \gt 0}$: by `Example (16.7 Normal)` and (16.2), $m _ {1}(X) = (\frac{\nu}{2\pi})^{n/2}\exp(-\frac{1}{2}n\nu\widehat{\sigma} _ {\mathrm{mle}}^{2} - \frac{1}{2}T _ {n}^{2})$ where $T _ {n} := \sqrt{n\nu}(\bar{X} _ {n} - \mu _ {0})$ is the exact $z$-statistic, while $m _ {2}(X) = (\frac{\nu}{2\pi})^{n/2}\exp(-\frac{1}{2}n\nu\widehat{\sigma} _ {\mathrm{mle}}^{2})\sqrt{\frac{\bar{\nu}}{n\nu + \bar{\nu}}}\exp(-\frac{1}{2}\frac{\bar{\nu}}{n\nu + \bar{\nu}}T _ {n}^{2})$, giving the exact Bayes factor $\mathrm{BF} _ {21}(X) = \sqrt{\frac{\bar{\nu}}{n\nu + \bar{\nu}}}\exp(\frac{1}{2}\frac{n\nu}{n\nu + \bar{\nu}}T _ {n}^{2})$. Consequently: (i) for *any* fixed sample and arbitrarily large $z$-statistic $\vert T _ {n}\vert$, letting the alternative prior become diffuse ($\bar{\nu} \downarrow 0$) drives $\mathrm{BF} _ {21}(X) \to 0$ and $\pi _ {1}(X) \to 1$ (favoring the point null with certainty!); and (ii) for any fixed $\bar{\nu} \gt 0$, along samples with fixed frequentist significance $\vert T _ {n}\vert = z _ {1 - \alpha/2}$ as $n \to \infty$, $\mathrm{BF} _ {21}(X) \sim (\frac{\bar{\nu}}{n\nu})^{1/2}e^{z _ {1-\alpha/2}^{2}/2} \to 0$ (matching the $\exp(-\frac{1}{2}(\mathrm{BIC} _ {2} - \mathrm{BIC} _ {1})) = n^{-(k _ {2}-k _ {1})/2}\exp(\ell _ {n,2}(\widehat{\theta} _ {2}) - \ell _ {n,1}(\widehat{\theta} _ {1}))$ dimension penalty of `hansen_2022_econometrics :: Theorem 28.1`).

**Note.** Section 16.11 Bayesian Hypothesis Testing. Source passage: Ch_16/Ch_16.md, lines 569-569; manuscript p. 331.

**Note (references).** (1) Bartlett, Maurice S. (1957): “A comment on D. V. Lindley’s statistical paradox,” *Biometrika*, 44, 533-534. · [DOI 10.1093/biomet/44.3-4.533](https://doi.org/10.1093/biomet/44.3-4.533) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Lindley, Dennis V. (1957): “A statistical paradox,” *Biometrika*, 44, 187-192. · [DOI 10.1093/biomet/44.1-2.187](https://doi.org/10.1093/biomet/44.1-2.187)

---

### Result (16.11 posterior odds decision rule)

**Depends on:** Definition (16.11 Bayes test), Definition (16.11 prior odds and Bayes Factor)

**Regime.** Two models with specified prior probabilities and marginal likelihoods. No moment condition.

**Delivers.** Bayes decision rule using prior odds and the Bayes Factor.

**Statement.**
Thus we select $ℍ _ {2}$ over $ℍ _ {1}$ is the posterior odds exceed 1, or equivalently if the prior odds multiplied by the Bayes Factor exceeds one. When models are given equal prior probability we select $ℍ _ {2}$ over $ℍ _ {1}$ when the Bayes Factor exceeds one.

**Proof.**
When comparing two models, say $ℍ _ {1}$ versus $ℍ _ {2}$, we select $ℍ _ {2}$ if

$$
    \pi _ {1} m _ {1}(X)\lt\pi _ {2} m _ {2}(X)
$$

or equivalently if

$$
    1\lt\frac{\pi _ {2}}{\pi _ {1}} \frac{m _ {2}(X)}{m _ {1}(X)} .
$$

**Note (addendum).** Mathematical completion: Requires $\pi _ {1} \gt 0$, $0 \lt m _ {1}(X) \lt \infty$, and $m _ {2}(X) \lt \infty$ (along with $0 \lt \sum _ {i=1}^{J} \pi _ {i}m _ {i}(X) \lt \infty$), so $\pi _ {1}m _ {1}(X) \gt 0$ and dividing $\pi _ {1}m _ {1}(X) \lt \pi _ {2}m _ {2}(X)$ by $\pi _ {1}m _ {1}(X)$ preserves the strict inequality while cancelling the common normalizing denominator of $\pi _ {2}(X)/\pi _ {1}(X) = (\pi _ {2}/\pi _ {1})(m _ {2}(X)/m _ {1}(X))$; when $\pi _ {1} = \pi _ {2} \gt 0$, $\pi _ {2}/\pi _ {1} = 1$ reduces the rule to $m _ {2}(X)/m _ {1}(X) \gt 1$ (and at the tie $\pi _ {2}(X)/\pi _ {1}(X) = 1$, posterior expected ${0}\text{-}{1}$ losses of $ℍ _ {1}$ and $ℍ _ {2}$ are equal; in the statement, `Note (printed slip)` flags "is the posterior odds exceed 1" for "if the posterior odds exceed 1"). Under Laplace's approximation (`hansen_2022_econometrics :: Theorem 28.1`), $2\log(m _ {2}(X)/m _ {1}(X)) = \mathrm{BIC} _ {1} - \mathrm{BIC} _ {2} + O _ {p}(1)$, so $m _ {2}(X)/m _ {1}(X) \gt 1$ is approximated in large samples by selecting $ℍ _ {2}$ when $\mathrm{BIC} _ {2} \lt \mathrm{BIC} _ {1}$ (`hansen_2022_econometrics :: Result (28.3 BIC as approximate Bayes model selection)`).

**Note.** The two preceding displays rewrite the comparison of posterior model probabilities as a comparison of odds. Section 16.11 Bayesian Hypothesis Testing. Source passage: Ch_16/Ch_16.md, lines 570-570; proof lines 557-567; manuscript p. 331.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch16/HPDModelSelectionAndSampling.lean#L168-L189)

---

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

---

### Definition (16.13 recentered posterior density)

**Depends on:** Definition (16.3 posterior density)

**Statement.**
We state the results for the general case of a vector-valued estimator. Let $\theta$ be $k \times 1$. Define the rescaled parameter $\zeta=\sqrt{n}\left(\widehat{\theta} _ {\text {mle }}-\theta\right)$ and the recentered posterior density

$$
    \pi^{\ast}(\zeta \mid X)=\pi\left(\widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta \mid X\right) . \qquad (16.3)
$$

**Note (addendum).** Equation (16.3) omits the Jacobian factor $n^{-k/2}$ of $\theta=\widehat{\theta} _ {\mathrm{mle}}-n^{-1/2}\zeta$: the normalized conditional density of $\zeta$ (needed for Theorem 16.2) is $n^{-k/2}\pi(\widehat{\theta} _ {\mathrm{mle}}-n^{-1/2}\zeta\mid X)$, though $n^{-k/2}$ cancels in the density ratios $\pi^\ast(\zeta\mid X)/\pi^\ast(0\mid X)$.

**Note (addendum).** Mathematical completion: For $\Theta \subseteq ℝ^{k}$ ($k \ge 1$), sample-measurable $\widehat{\theta} _ {\mathrm{mle}} \in ℝ^{k}$, and a proper posterior $\pi(\cdot \mid X)$ ($0 \lt m(X) \lt \infty$, extending $\pi(\theta \mid X) := 0$ for $\theta \in ℝ^{k} \setminus \Theta$), the affine bijection $\theta = T _ {n}(\zeta) = \widehat{\theta} _ {\mathrm{mle}} - n^{-1/2}\zeta$ maps $\Theta _ {n}^{\ast} := \sqrt{n}(\widehat{\theta} _ {\mathrm{mle}} - \Theta) \subseteq ℝ^{k}$ onto $\Theta$ with absolute Jacobian determinant $\vert\det(-n^{-1/2}𝑰 _ {k})\vert = n^{-k/2} \gt 0$. By `Theorem 4.24`, the *normalized* posterior Lebesgue density of $\zeta = \sqrt{n}(\widehat{\theta} _ {\mathrm{mle}} - \theta)$ given $X$ on $ℝ^{k}$ is $\tilde{\pi}^{\ast}(\zeta \mid X) := n^{-k/2}\pi(\widehat{\theta} _ {\mathrm{mle}} - n^{-1/2}\zeta \mid X)\mathbb{1} _ {\Theta _ {n}^{\ast}}(\zeta)$ satisfying $\int _ {ℝ^{k}} \tilde{\pi}^{\ast}(\zeta \mid X)\thinspace d\zeta = 1$, whereas the printed formula $\pi^{\ast}(\zeta \mid X) = \pi(\widehat{\theta} _ {\mathrm{mle}} - n^{-1/2}\zeta \mid X)$ omits the $n^{-k/2}$ Jacobian factor and integrates to $n^{k/2}$ (`Note (addendum)`).

**Note.** The centering statistic is the maximum likelihood estimator. The dimension of the parameter is k. Section 16.13 Asymptotic Distribution. Source passage: Ch_16/Ch_16.md, lines 595-599; manuscript p. 332.

---

### Theorem 16.2

**Depends on:** Definition (16.13 recentered posterior density), Theorem 10.9

**Regime.** i.i.d. parametric model. The true parameter is interior to the prior support and the prior is continuous near it. inherited: Theorem 10.9.

**Delivers.** Pointwise convergence in probability to the stated normal density with Fisher information as its precision.

**Statement.**
**Theorem 16.2** **Bernstein-von Mises**. Assume the conditions of Theorem 10.9 hold, $\theta _ {0}$ is in the interior of the support of the prior $\pi(\theta)$, and the prior is continuous in a neighborhood of $\theta _ {0}$. As $n \rightarrow \infty$

$$
    \pi^{\ast}(\zeta \mid X) \underset{p}{\longrightarrow} \frac{\mathop{\mathrm{det}}\nolimits\left(ℐ _ {\theta}\right)^{k / 2}}{(2 \pi)^{k / 2}} \exp \left(-\frac{1}{2} \zeta^{\prime} ℐ _ {\theta} \zeta\right) .
$$

**Referenced equations:**

$$
    \pi^{\ast}(\zeta \mid X)=\pi\left(\widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta \mid X\right) . \qquad (16.3)
$$

**Proof.**
Using the ratio of recentered densities (16.3) we see that

$$
    \begin{aligned}
    \frac{\pi^{\ast}(\zeta \mid X)}{\pi^{\ast}(0 \mid X)} & =\frac{\pi\left(\widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2}+\zeta \mid X\right)}{\pi\left(\widehat{\theta} _ {\mathrm{mle}} \mid X\right)} \cr
    & =\frac{L _ {n}\left(X \mid \widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta\right)}{L _ {n}\left(X \mid \widehat{\theta} _ {\mathrm{mle}}\right)} \frac{\pi\left(\widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta\right)}{\pi\left(\widehat{\theta} _ {\mathrm{mle}}\right)} .
    \end{aligned}
$$

For fixed $\zeta$ the prior satisfies

$$
    \frac{\pi\left(\widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta\right)}{\pi\left(\widehat{\theta} _ {\mathrm{mle}}\right)} \underset{p}{\longrightarrow} 1 .
$$

By a Taylor series expansion and the first-order condition for the MLE

$$
    \begin{aligned}
    \ell _ {n}\left(\widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta\right)-\ell _ {n}\left(\widehat{\theta} _ {\mathrm{mle}}\right) & =-n^{-1 / 2} \frac{\partial}{\partial \theta} \ell _ {n}\left(\widehat{\theta} _ {\mathrm{mle}}\right)^{\prime} \zeta+\frac{1}{2 n} \zeta^{\prime} \frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \ell _ {n}\left(\theta^{\ast}\right) \zeta \cr
    & =\frac{1}{2 n} \zeta^{\prime} \frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \ell _ {n}\left(\theta^{\ast}\right) \zeta \cr
    & \xrightarrow[p]{ }-\frac{1}{2} \zeta^{\prime} ℐ _ {\theta} \zeta
    \end{aligned} \qquad (16.4)
$$

where $\theta^{\ast}$ is intermediate between $\widehat{\theta} _ {\text {mle }}$ and $\widehat{\theta} _ {\text {mle }}-n^{-1 / 2} \zeta$. Therefore the ratio of likelihoods satisfies

$$
    \frac{L _ {n}\left(X \mid \widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta\right)}{L _ {n}\left(X \mid \widehat{\theta} _ {\mathrm{mle}}\right)}=\exp \left(\ell _ {n}\left(\widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta\right)-\ell _ {n}\left(\widehat{\theta} _ {\mathrm{mle}}\right)\right) \xrightarrow[p]{ } \exp \left(-\frac{1}{2} \zeta^{\prime} ℐ _ {\theta} \zeta\right) .
$$

Together we have shown that

$$
    \frac{\pi^{\ast}(\zeta \mid X)}{\pi^{\ast}(0 \mid X)} \underset{p}{\longrightarrow} \exp \left(-\frac{1}{2} \zeta^{\prime} ℐ _ {\theta} \zeta\right) .
$$

This shows that the posterior density $\pi^{\ast}(\zeta \mid X)$ is asymptotically proportional to $\exp \left(-\frac{1}{2} \zeta^{\prime} ℐ _ {\theta} \zeta\right)$, which is the multivariate normal distribution, as stated.

**Note (printed slip).** The printed determinant exponent is $k/2$, whereas the normal density with precision $ℐ _ \theta$ takes exponent ${1}/2$.

**Note (printed slip).** In the first display of the proof, the numerator prints $\pi(\widehat{\theta} _ {\mathrm{mle}}-n^{-1/2}+\zeta\mid X)$; read $\pi(\widehat{\theta} _ {\mathrm{mle}}-n^{-1/2}\zeta\mid X)$, as in (16.3) and the next line.

**Note (addendum).** Mathematical completion (valid total-variation proof of the Bernstein-von Mises Theorem 16.2 and misspecification failure): Classic provenance: Le Cam (1953) and van der Vaart (1998, Theorem 10.1) (compare Laplace's expansion in companion `hansen_2022_econometrics :: Theorem 28.1`). (1) *Exact hypotheses*: Assume a proper prior $\int _ {\Theta} \pi(\theta)\thinspace d\theta = 1$ on $\Theta \subseteq ℝ^{k}$, $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, $\pi$ continuous at $\theta _ {0}$, and *strictly positive* $\pi(\theta _ {0}) \gt 0$: assuming $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\mathop{\mathrm{supp}}\nolimits(\pi))$ with $\pi$ continuous does *not* force $\pi(\theta _ {0}) \gt 0$ (counterexample: for $k = 1$, $\Theta = [-1, 1]$, $\theta _ {0} = 0$, and $\pi(\theta) = \frac{3}{2}\theta^{2}\mathbb{1} _ {[-1,1]}(\theta)$, $\mathop{\mathrm{supp}}\nolimits(\pi) = [-1, 1]$ has interior $(-1, 1) \ni 0$, yet $\pi(0) = 0$ and with $Z _ {n} = \sqrt{n}\widehat{\theta} _ {\mathrm{mle}} \xrightarrow{d} Z \sim \mathrm{N}(0, ℐ _ {\theta}^{-1})$ the rescaled posterior converges in distribution to a random bimodal density proportional to $(Z - \zeta)^{2}e^{-ℐ _ {\theta}\zeta^{2}/2}$!). In addition, because `Theorem 10.9` assumes only a locally Lipschitz score rather than $C^{2}$ smoothness, step (16.4) requires $\theta \mapsto \log f(x \mid \theta)$ to be $C^{2}$ on an open ball $B(\theta _ {0}, 2\delta) \subseteq \Theta$ with uniform Hessian convergence $\sup _ {\theta \in B(\theta _ {0}, 2\delta)} \Vert\frac{1}{n}\frac{\partial^{2}\ell _ {n}(\theta)}{\partial\theta\partial\theta^{\prime}} + ℋ _ {\theta}(\theta)\Vert \xrightarrow{p} 0$, where the expected Hessian function $ℋ _ {\theta}(\theta)$ of `Definition (10.13 expected Hessian function)` is continuous at $\theta _ {0}$ with $ℋ _ {\theta}(\theta _ {0}) = ℐ _ {\theta}$ (under correct specification $ℋ _ {\theta} = ℐ _ {\theta} \gt 0$ by `Theorem 10.5`, with smallest eigenvalue $\lambda _ {\min} \gt 0$ by Horn and Johnson (2012, Theorem 4.1.5)), plus global likelihood separation outside neighborhoods of $\theta _ {0}$ (`Theorem 10.8` when $\Theta$ is compact, or uniformly exponentially powerful tests on non-compact $\Theta$ as in van der Vaart (1998, Lemma 10.3) and van der Vaart (1998, Theorem 10.1)). (2) *Closing the normalizing-constant and* $L^{1}$ */ total-variation gap*: Showing $r _ {n}(\zeta) := \tilde{\pi}^{\ast}(\zeta \mid X)/\tilde{\pi}^{\ast}(0 \mid X) \xrightarrow{p} e^{-\zeta^{\prime}ℐ _ {\theta}\zeta/2}$ for fixed $\zeta$ yields $\tilde{\pi}^{\ast}(\zeta \mid X) = r _ {n}(\zeta)/I _ {n} \xrightarrow{p} \phi _ {\theta}(\zeta) := (2\pi)^{-k/2}\det(ℐ _ {\theta})^{1/2}e^{-\zeta^{\prime}ℐ _ {\theta}\zeta/2}$ (for the normalized density $\tilde{\pi}^{\ast}$ of `Definition (16.13 recentered posterior density)`) only after proving $I _ {n} := \int _ {ℝ^{k}} r _ {n}(u)\thinspace du \xrightarrow{p} (2\pi)^{k/2}\det(ℐ _ {\theta})^{-1/2}$. Shrinking ${\delta \gt 0}$ so $\frac{1}{2}\pi(\theta _ {0}) \le \pi(\theta) \le 2\pi(\theta _ {0})$ and $\Vert ℋ _ {\theta}(\theta) - ℐ _ {\theta}\Vert \le \lambda _ {\min}/4$ on $B(\theta _ {0}, 2\delta)$, let $E _ {n}$ be the event where $\Vert\widehat{\theta} _ {\mathrm{mle}} - \theta _ {0}\Vert \lt \delta/2$, $\frac{\partial\ell _ {n}(\widehat{\theta} _ {\mathrm{mle}})}{\partial\theta} = 0$, and $\sup _ {\theta \in B(\theta _ {0}, 2\delta)} \Vert\frac{1}{n}\frac{\partial^{2}\ell _ {n}(\theta)}{\partial\theta\partial\theta^{\prime}} + ℐ _ {\theta}\Vert \le \lambda _ {\min}/2$, so $ℙ[E _ {n}] \to 1$. Splitting $ℝ^{k}$ into $A _ {n} = \lbrace\Vert u\Vert \le \delta\sqrt{n}\rbrace$ and $A _ {n}^{c} = \lbrace\Vert u\Vert \gt \delta\sqrt{n}\rbrace$: on $E _ {n} \cap A _ {n}$, integral-form Taylor expansion (16.4) (`Theorem A.16`) gives $r _ {n}(u) \le 4\exp(-\frac{1}{4}\lambda _ {\min}\Vert u\Vert^{2}) \in L^{1}(ℝ^{k})$ while $\sup _ {u \in K} \vert r _ {n}(u) - e^{-u^{\prime}ℐ _ {\theta}u/2}\vert \xrightarrow{p} 0$ on every compact $K \subset ℝ^{k}$, so Lebesgue's Dominated Convergence Theorem (Bass (2024, Theorem 7.9); `Theorem A.26`, applied along a.s.-convergent subsequences) gives $\int _ {A _ {n}} \vert r _ {n}(u) - e^{-u^{\prime}ℐ _ {\theta}u/2}\vert\thinspace du \xrightarrow{p} 0$; on $A _ {n}^{c}$, $\Vert\theta - \theta _ {0}\Vert \gt \delta/2$ for $\theta = \widehat{\theta} _ {\mathrm{mle}} - n^{-1/2}u$ on $E _ {n}$, so by the uniform convergence (10.6) in the proof of `Theorem 10.8` (`Theorem 18.2`), together with identification, continuity of $\ell$ and compactness of $\Theta$, there exists $\varepsilon _ {\delta} \gt 0$ such that w.p.a. ${1}$, $\ell _ {n}(\theta) - \ell _ {n}(\widehat{\theta} _ {\mathrm{mle}}) \le -n\varepsilon _ {\delta}$ uniformly on $\lbrace\theta \in \Theta : \Vert\theta - \theta _ {0}\Vert \ge \delta/2\rbrace$, giving $\int _ {A _ {n}^{c}} r _ {n}(u)\thinspace du \le \frac{2n^{k/2}}{\pi(\theta _ {0})}e^{-n\varepsilon _ {\delta}}\int _ {\Theta} \pi(\theta)\thinspace d\theta = \frac{2n^{k/2}e^{-n\varepsilon _ {\delta}}}{\pi(\theta _ {0})} \to 0$ (confirming $0 \lt m(X) \lt \infty$ w.p.a. ${1}$). Hence $I _ {n} \xrightarrow{p} (2\pi)^{k/2}\det(ℐ _ {\theta})^{-1/2}$, yielding Scheffe's $L^{1}$ / total-variation convergence $2\Vert P _ {\theta \mid X} - \mathrm{N}(\widehat{\theta} _ {\mathrm{mle}}, n^{-1}ℐ _ {\theta}^{-1})\Vert _ {\mathrm{TV}} = 2\Vert P _ {\zeta \mid X} - \mathrm{N}(0, ℐ _ {\theta}^{-1})\Vert _ {\mathrm{TV}} = \int _ {ℝ^{k}} \vert\tilde{\pi}^{\ast}(\zeta \mid X) - \phi _ {\theta}(\zeta)\vert\thinspace d\zeta \xrightarrow{p} 0$ (van der Vaart (1998, Theorem 10.1)), which implies that $1 - \eta$ equal-tailed ($k = 1$) credible intervals have asymptotic frequentist coverage $1 - \eta$ under correct specification. The same holds for $1 - \eta$ HPD sets, because the convergence is also locally uniform: in the $\zeta$ scale an HPD set is $C _ {n} = \lbrace\zeta : \tilde{\pi}^{\ast}(\zeta \mid X) \ge t _ {n}\rbrace$ with posterior probability $1 - \eta$, and $\sup _ {\zeta \in K} \vert\tilde{\pi}^{\ast}(\zeta \mid X) - \phi _ {\theta}(\zeta)\vert \xrightarrow{p} 0$ on every compact $K$ since $\tilde{\pi}^{\ast} = r _ {n}/I _ {n}$. Let $E _ {t} = \lbrace\phi _ {\theta} \ge t\rbrace$, an ellipsoid with Lebesgue-null boundary for $0 \lt t \lt \max \phi _ {\theta}$, and let $t^{\ast}$ solve $\int _ {E _ {t^{\ast}}} \phi _ {\theta} = 1 - \eta$; since $t \mapsto \int _ {E _ {t}} \phi _ {\theta}$ is continuous and strictly decreasing, and the $L^{1}$ and locally uniform convergence give $\int _ {\lbrace\tilde{\pi}^{\ast} \ge t\rbrace} \tilde{\pi}^{\ast} \xrightarrow{p} \int _ {E _ {t}} \phi _ {\theta}$ for each such $t$, we get $t _ {n} \xrightarrow{p} t^{\ast}$. Fix $\epsilon \in (0, t^{\ast}/2)$ and a closed ball $K \supseteq E _ {t^{\ast}/2}$ with $\int _ {K^{c}} \phi _ {\theta} \lt \epsilon$; then w.p.a. ${1}$, $E _ {t^{\ast} + \epsilon} \subseteq C _ {n}$ and $C _ {n} \cap K \subseteq E _ {t^{\ast} - \epsilon}$. Now $\theta _ {0} \in C(X)$ iff $\zeta _ {0} := \sqrt{n}(\widehat{\theta} _ {\mathrm{mle}} - \theta _ {0}) \in C _ {n}$, and $\zeta _ {0} \xrightarrow{d} Z \sim \mathrm{N}(0, ℐ _ {\theta}^{-1})$, whose density is $\phi _ {\theta}$, by `Theorem 10.9`. `Theorem 8.6` applied to the indicators of $E _ {t^{\ast} \pm \epsilon}$ and $K$ (whose boundaries are $Z$-null) puts the coverage $ℙ[\zeta _ {0} \in C _ {n}]$ between $ℙ[Z \in E _ {t^{\ast} + \epsilon}] - o(1)$ and $ℙ[Z \in E _ {t^{\ast} - \epsilon}] + \epsilon + o(1)$, and letting ${\epsilon \downarrow 0}$ gives $1 - \eta$. (3) *Failure of credible-set frequentist coverage under misspecification* (Kleijn and van der Vaart (2012, Theorem 2.1)): Under model misspecification (`Definition 10.12`, `Theorem 10.15`, `Theorem 10.16`, where $\theta _ {0}$ is the pseudo-true parameter and $ℋ _ {\theta} \ne ℐ _ {\theta}$), the exact same Taylor expansion (16.4) around the QMLE $\widehat{\theta} _ {\mathrm{qmle}}$ replaces $ℐ _ {\theta}$ by the expected Hessian $ℋ _ {\theta} \gt 0$, giving $\Vert P _ {\theta \mid X} - \mathrm{N}(\widehat{\theta} _ {\mathrm{qmle}}, n^{-1}ℋ _ {\theta}^{-1})\Vert _ {\mathrm{TV}} \xrightarrow{p} 0$, whereas `Theorem 10.16` shows $\sqrt{n}(\widehat{\theta} _ {\mathrm{qmle}} - \theta _ {0}) \xrightarrow{d} \mathrm{N}(0, ℋ _ {\theta}^{-1}ℐ _ {\theta}ℋ _ {\theta}^{-1})$! Consequently, for $k = 1$ the $1 - \eta$ Bayes credible interval $C _ {n}(X) = \widehat{\theta} _ {\mathrm{qmle}} \pm z _ {1 - \eta/2}(nℋ _ {\theta})^{-1/2} + o _ {p}(n^{-1/2})$ has limiting frequentist coverage $\lim _ {n \to \infty} ℙ _ {0}[\theta _ {0} \in C _ {n}(X)] = 2\Phi(z _ {1 - \eta/2}\sqrt{ℋ _ {\theta}/ℐ _ {\theta}}) - 1 \ne 1 - \eta$ whenever $ℋ _ {\theta} \ne ℐ _ {\theta}$ (systematically undercovering $\theta _ {0}$ whenever $ℐ _ {\theta} \gt ℋ _ {\theta}$, formalizing Section 16.1's warning).

**Note.** Here $ℐ _ \theta$ is the Fisher information matrix at $\theta _ 0$ from Theorem 10.9, and pointwise convergence holds once $\pi^\ast(\zeta\mid X)$ includes the change-of-variables Jacobian $n^{-k/2}$ omitted in (16.3). Section 16.13 Asymptotic Distribution. Source passage: Ch_16/Ch_16.md, lines 601-605; proof lines 627-664; manuscript p. 332.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Kleijn, Bas J. K. and Aad W. van der Vaart (2012): “The Bernstein-von-Mises theorem under misspecification,” *Electronic Journal of Statistics*, 6, 354-381. · [DOI 10.1214/12-ejs675](https://doi.org/10.1214/12-ejs675) (5) Le Cam, Lucien (1953): “On some asymptotic properties of maximum likelihood estimates and related Bayes’ estimates,” *University of California Publications in Statistics*, 1, 277-330. · No DOI, ISBN or JSTOR identifier found. (6) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_PSE/Ch16/BernsteinVonMises.lean#L1088-L1134). Added: the density is positive at every observation and at every parameter value in the parameter space. So its support cannot depend on the parameter.

---

### Theorem 16.3

**Depends on:** Theorem 16.2, Definition (16.4 Bayes estimator and posterior mean), Definition (16.13 recentered posterior density), Theorem 10.9

**Regime.** i.i.d. parametric model under the Bernstein-von Mises hypotheses. inherited: Theorem 16.2.

**Delivers.** Asymptotic equivalence to the MLE and convergence in distribution of the centered, scaled posterior mean to a normal vector with inverse Fisher information as covariance.

**Statement.**
**Theorem 16.3** Assume the conditions of Theorem 16.2 hold. As $n \rightarrow \infty$

$$
    \sqrt{n}\left(\widehat{\theta} _ {\text {Bayes }}-\theta _ {0}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, ℐ _ {\theta}^{-1}\right) .
$$

**Referenced equations:**

$$
    \begin{aligned}
    \ell _ {n}\left(\widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta\right)-\ell _ {n}\left(\widehat{\theta} _ {\mathrm{mle}}\right) & =-n^{-1 / 2} \frac{\partial}{\partial \theta} \ell _ {n}\left(\widehat{\theta} _ {\mathrm{mle}}\right)^{\prime} \zeta+\frac{1}{2 n} \zeta^{\prime} \frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \ell _ {n}\left(\theta^{\ast}\right) \zeta \cr
    & =\frac{1}{2 n} \zeta^{\prime} \frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \ell _ {n}\left(\theta^{\ast}\right) \zeta \cr
    & \xrightarrow[p]{ }-\frac{1}{2} \zeta^{\prime} ℐ _ {\theta} \zeta
    \end{aligned} \qquad (16.4)
$$

**Proof.**
A technical demonstration shows that for any ${\eta\gt0}$ it is possible to find a compact set $C$ symmetric about zero such that the posterior $\pi^{\ast}(\zeta \mid X)$ concentrates in $C$ with probability exceeding $1-\eta$. Consequently it it sufficient to treat the posterior as if it is truncated on this set. For a full proof of this technical detail see Section 10.3 of van der Vaart (1998).

Theorem 16.2 showed that the recentered posterior density converges pointwise to a normal density. We extend this result to uniform convergence over $C$. Since $\frac{1}{n} \frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} \ell _ {n}(\theta)$ converges uniformly in probability to its expectation in a neighborhood of $\theta _ {0}$ under the assumptions of Theorem 10.9, the convergence in (16.4) is uniform for $\zeta \in C$. This implies that the remaining convergence statements are uniform as well and we conclude that the recentered posterior density converges uniformly to a normal density $\phi _ {\theta}(\zeta)$.

The difference between the posterior mean and the MLE equals

$$
    \begin{aligned}
    \sqrt{n}\left(\widehat{\theta} _ {\text {Bayes }}-\widehat{\theta} _ {\mathrm{mle}}\right) & =\sqrt{n} \int\left(\theta-\widehat{\theta} _ {\mathrm{mle}}\right) \pi(\theta \mid X) d \theta-\widehat{\theta} _ {\mathrm{mle}} \cr
    & =\int \zeta \pi\left(\widehat{\theta} _ {\mathrm{mle}}-n^{-1 / 2} \zeta \mid X\right) d \zeta \cr
    & =\int \zeta \pi^{\ast}(\zeta \mid X) d \zeta \cr
    & =\widehat{m},
    \end{aligned}
$$

the mean of the recentered posterior density. We calculate that

$$
    \begin{aligned}
    \vert\widehat{m}\vert & =\left\vert\int _ {C} \zeta \pi^{\ast}(\zeta \mid X) d \zeta\right\vert \cr
    & =\left\vert\int _ {C} \zeta \phi _ {\theta}(\zeta) d \zeta+\int _ {C} \zeta\left(\pi^{\ast}(\zeta \mid X)-\phi _ {\theta}(\zeta)\right) d \zeta\right\vert \cr
    & =\left\vert\int _ {C} \zeta\left(\pi^{\ast}(\zeta \mid X)-\phi _ {\theta}(\zeta)\right) d \zeta\right\vert \cr
    & \leq \int _ {C}\vert\zeta\vert\left\vert\pi^{\ast}(\zeta \mid X)-\phi _ {\theta}(\zeta)\right\vert d \zeta \cr
    & \leq \int _ {C}\vert\zeta\vert d \zeta \sup _ {\zeta \in C}\left\vert\pi^{\ast}(\zeta \mid X)-\phi _ {\theta}(\zeta)\right\vert \cr
    & =o _ {p}(1).
    \end{aligned}
$$

The third equality uses the fact that the mean of the normal density $\phi _ {\theta}(\zeta)$ is zero and the final $o _ {p}(1)$ holds because the posterior converges uniformly to the normal density and the set $C$ is compact.

We have showed that

$$
    \sqrt{n}\left(\widehat{\theta} _ {\text {Bayes }}-\widehat{\theta} _ {\mathrm{mle}}\right)=\widehat{m} \underset{p}{\longrightarrow} 0 .
$$

This shows that $\widehat{\theta} _ {\text {Bayes }}$ and $\widehat{\theta} _ {\text {mle }}$ are asymptotically equivalent. Since the latter has the asymptotic distribution $\mathrm{N}\left(0, ℐ _ {\theta}^{-1}\right)$ under Theorem 10.9, so does $\widehat{\theta} _ {\text {Bayes }}$.

**Note (printed slip).** In the display for $\sqrt{n}(\widehat{\theta} _ {\mathrm{Bayes}}-\widehat{\theta} _ {\mathrm{mle}})$, the first line prints a trailing $-\widehat{\theta} _ {\mathrm{mle}}$ after $\sqrt{n}\int(\theta-\widehat{\theta} _ {\mathrm{mle}})\pi(\theta\mid X)\thinspace d\theta$; omit that trailing $-\widehat{\theta} _ {\mathrm{mle}}$, since $\widehat{\theta} _ {\mathrm{mle}}$ is already subtracted inside the integral.

**Note (addendum).** The proof identifies the scaled posterior mean minus the MLE with the mean of the recentered parameter. With $\zeta=\sqrt n(\widehat\theta _ {\mathrm{mle}}-\theta)$ the sign is negative, and integration in the new coordinates requires the normalized transformed density.

**Note (addendum).** Mathematical completion (valid proof of Theorem 16.3, tail integrability, and asymptotic efficiency): Classic provenance: van der Vaart (1998, Theorem 10.8) (generalizing polynomial-loss Bayes estimators via LAN). Posterior probability concentration $\int _ {ℝ^{k} \setminus C} \tilde{\pi}^{\ast}(\zeta \mid X)\thinspace d\zeta \lt \eta$ alone does *not* justify dropping the exterior integral in $\widehat{m} := \int _ {ℝ^{k}} \zeta\tilde{\pi}^{\ast}(\zeta \mid X)\thinspace d\zeta$ (with Euclidean norms $\Vert\widehat{m}\Vert, \Vert\zeta\Vert$ in place of scalar bars and $\sqrt{n}(\widehat{\theta} _ {\mathrm{Bayes}} - \widehat{\theta} _ {\mathrm{mle}}) = -\widehat{m}$ under the normalized density $\tilde{\pi}^{\ast}$ of `Definition (16.13 recentered posterior density)`), because small tail probability can carry unbounded first moment unless $\Vert\zeta\Vert\tilde{\pi}^{\ast}(\zeta \mid X)$ is uniformly integrable; on a general (possibly unbounded) $\Theta \subseteq ℝ^{k}$, one must explicitly assume finite prior first moment $\int _ {\Theta} \Vert\theta\Vert\pi(\theta)\thinspace d\theta \lt \infty$ (automatic when $\Theta$ is compact as in `Theorem 10.8`) together with uniform exponential likelihood separation outside neighborhoods of $\theta _ {0}$ (van der Vaart (1998, Lemma 10.3); van der Vaart (1998, Theorem 10.8)). Under the conditions and notation ($A _ {n}, E _ {n}, r _ {n}, I _ {n} \xrightarrow{p} c _ {0} := (2\pi)^{k/2}\det(ℐ _ {\theta})^{-1/2} \gt 0$) of our completion of `Theorem 16.2` plus $\int _ {\Theta} \Vert\theta\Vert\pi(\theta)\thinspace d\theta \lt \infty$, fix ${\varepsilon \gt 0}$ and take a closed ball $C = \lbrace u \in ℝ^{k} : \Vert u\Vert \le M\rbrace$: (1) on $C = -C$, odd symmetry $\int _ {C} u\phi _ {\theta}(u)\thinspace du = 0$ (`Theorem 2.16`) and $L^{1}$ convergence from `Theorem 16.2` give $\Vert\int _ {C} u\tilde{\pi}^{\ast}(u \mid X)\thinspace du\Vert = \Vert\int _ {C} u(\tilde{\pi}^{\ast}(u \mid X) - \phi _ {\theta}(u))\thinspace du\Vert \le M\int _ {ℝ^{k}} \vert\tilde{\pi}^{\ast}(u \mid X) - \phi _ {\theta}(u)\vert\thinspace du \xrightarrow{p} 0$ for every fixed $M \gt 0$; (2) on $A _ {n} \setminus C = \lbrace M \lt \Vert u\Vert \le \delta\sqrt{n}\rbrace$, on $E _ {n} \cap \lbrace I _ {n} \ge c _ {0}/2\rbrace$ (probability ${\to 1}$) the Gaussian bound $r _ {n}(u) \le 4e^{-\lambda _ {\min}\Vert u\Vert^{2}/4}$ gives $\int _ {A _ {n} \setminus C} \Vert u\Vert\tilde{\pi}^{\ast}(u \mid X)\thinspace du \le \frac{8}{c _ {0}}\int _ {\Vert u\Vert \gt M} \Vert u\Vert e^{-\lambda _ {\min}\Vert u\Vert^{2}/4}\thinspace du \lt \varepsilon/2$ for $M$ sufficiently large; and (3) on $A _ {n}^{c} = \lbrace\Vert u\Vert \gt \delta\sqrt{n}\rbrace$, changing variables back to $\theta = \widehat{\theta} _ {\mathrm{mle}} - n^{-1/2}u$ (`Theorem 4.24`) with $\Vert u\Vert \le \sqrt{n}(\Vert\theta _ {0}\Vert + \delta + \Vert\theta\Vert)$ on $E _ {n}$ gives, w.p.a. ${1}$, $\int _ {A _ {n}^{c}} \Vert u\Vert\tilde{\pi}^{\ast}(u \mid X)\thinspace du \le \frac{4n^{(k+1)/2}e^{-n\varepsilon _ {\delta}}}{c _ {0}\pi(\theta _ {0})}\int _ {\Theta} (\Vert\theta _ {0}\Vert + \delta + \Vert\theta\Vert)\pi(\theta)\thinspace d\theta \to 0$. Since ${\varepsilon \gt 0}$ is arbitrary, $\Vert\widehat{m}\Vert \xrightarrow{p} 0$, so $\sqrt{n}(\widehat{\theta} _ {\mathrm{Bayes}} - \widehat{\theta} _ {\mathrm{mle}}) = -\widehat{m} \xrightarrow{p} 0$, and Slutsky's theorem (`Theorem 8.7`) combined with `Theorem 10.9` yields $\sqrt{n}(\widehat{\theta} _ {\mathrm{Bayes}} - \theta _ {0}) = \sqrt{n}(\widehat{\theta} _ {\mathrm{mle}} - \theta _ {0}) - \widehat{m} \xrightarrow{d} \mathrm{N}(0, ℐ _ {\theta}^{-1})$, proving that $\widehat{\theta} _ {\mathrm{Bayes}}$ is asymptotically Cramér-Rao and locally asymptotically minimax efficient (`Definition 10.10`, `Theorem 10.10`; van der Vaart (1998, Theorem 8.8) and van der Vaart (1998, Theorem 8.11)). Under misspecification (`Theorem 10.16`, replacing $ℐ _ {\theta}$ by $ℋ _ {\theta} \gt 0$ in `Theorem 16.2`), the same argument gives $\sqrt{n}(\widehat{\theta} _ {\mathrm{Bayes}} - \widehat{\theta} _ {\mathrm{qmle}}) \xrightarrow{p} 0$ and hence $\sqrt{n}(\widehat{\theta} _ {\mathrm{Bayes}} - \theta _ {0}) \xrightarrow{d} \mathrm{N}(0, ℋ _ {\theta}^{-1}ℐ _ {\theta}ℋ _ {\theta}^{-1})$.

**Note.** The proof cites Section 10.3 of van der Vaart (1998) for the technical concentration step. Section 16.13 Asymptotic Distribution. Source passage: Ch_16/Ch_16.md, lines 611-615; proof lines 666-702; manuscript p. 332.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_PSE/Ch16/BernsteinVonMises.lean#L1136-L1216). Added: the density is positive at every observation and at every parameter value in the parameter space. So its support cannot depend on the parameter.

---

[Previous part](part_02.md) · End of [`ch16`](../ch16.md)
