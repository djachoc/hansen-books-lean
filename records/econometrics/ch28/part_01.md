[Econometrics: records](../README.md) / [`ch28`](../ch28.md) / part 1 of 7

### Definition (28.2 weighted mean-squared error)

**Depends on:** none

**Statement.**
To gain some basic understanding it may be helpful to start with a stylzed example. Suppose that we have a $K \times 1$ estimator $\widehat{\theta}$ which has expectation $\theta$ and known covariance matrix $𝑽$. An alternative feasible estimator is $\widetilde{\theta}=0$. The latter may seem like a silly estimator but it captures the feature that model selection typically concerns exclusion restrictions. In this context we can compare the accuracy of the two estimators by their **weighted mean-squared error (WMSE)**. For a given weight matrix $𝑾$ define

$$
    \text { wmse }[\widehat{\theta}]=\mathop{\mathrm{tr}}\nolimits\left(𝔼\left[(\widehat{\theta}-\theta)(\widehat{\theta}-\theta)^{\prime}\right] 𝑾\right)=𝔼\left[(\widehat{\theta}-\theta)^{\prime} 𝑾(\widehat{\theta}-\theta)\right] .
$$

The calculations simplify by setting $𝑾=𝑽^{-1}$ which we do for our remaining calculations.

**Note (addendum).** Mathematical completion: In `Mathlib` / `StatLean` terms, finite well-posedness of $\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]$ requires $\widehat{\theta} \in L^{2}(ℙ; ℝ^{K})$ ($𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$) and a symmetric positive semidefinite weight matrix $𝑾 \in ℝ^{K \times K}$ ($𝑾 \ge 0$, with $𝑾 \gt 0$ required so $\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}] = 0 \iff \widehat{\theta} = \theta$ $ℙ$-a.s.). Equality of the two displayed expressions follows from cyclic invariance of the trace on the rank-one product $(\widehat{\theta} - \theta)(\widehat{\theta} - \theta)^{\prime}𝑾$, namely $\mathop{\mathrm{tr}}\nolimits((\widehat{\theta} - \theta)(\widehat{\theta} - \theta)^{\prime}𝑾) = (\widehat{\theta} - \theta)^{\prime}𝑾(\widehat{\theta} - \theta)$, combined with entrywise linearity of expectation over the $K^{2}$ integrable coordinates of $(\widehat{\theta} - \theta)(\widehat{\theta} - \theta)^{\prime}$. Setting $𝑾 = 𝑽^{-1}$ additionally requires $𝑽 = \mathop{\mathrm{var}}\nolimits[\widehat{\theta}] \gt 0$ (symmetric positive definite, hence nonsingular with $(𝑽^{-1})^{\prime} = 𝑽^{-1} \gt 0$), and renders $\mathop{\mathrm{wmse}}\nolimits$ invariant under every nonsingular linear reparameterization $\theta^{\ast} = 𝑨\theta$, $\widehat{\theta}^{\ast} = 𝑨\widehat{\theta}$ ($\det 𝑨 \ne 0$) since $(\mathop{\mathrm{var}}\nolimits[\widehat{\theta}^{\ast}])^{-1} = (𝑨^{\prime})^{-1}𝑽^{-1}𝑨^{-1}$ (`hansen_2022_probabilitystatistics :: Definition (15.2 weighted mean squared error)`).

**Note.** Defines weighted mean-squared error (WMSE) for a general weight matrix $𝑾$ and sets the chapter's default normalization $𝑾=𝑽^{-1}$ when $\mathop{\mathrm{var}}\nolimits[\widehat{\theta}]=𝑽$. Section 28.2 Model Selection. Source passage: Ch_28/Ch_28.md, lines 25-31; manuscript p. 871.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Result (28.2 WMSE under exclusion restriction)

**Depends on:** Definition (28.2 weighted mean-squared error), Exercise 28.1

**Regime.** Unbiased $K \times 1$ estimator $\widehat{\theta}$ with known covariance matrix $𝑽$, restricted zero estimator $\widetilde{\theta}=0$, and weight matrix $𝑾=𝑽^{-1}$.

**Delivers.** Exact WMSE identities $\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}]=K$ and $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}]=\theta'𝑽^{-1}\theta\stackrel{\text{def}}{=}\lambda$.

**Statement.**
For our two estimators we calculate that

$$
    \begin{aligned}
    & \text { wmse }[\widehat{\theta}]=K  \qquad (28.1)
    \end{aligned}
$$

$$
    \begin{aligned}
    & \text { wmse }[\widetilde{\theta}]=\theta^{\prime} 𝑽^{-1} \theta \stackrel{\text { def }}{=} \lambda . \qquad (28.2)
    \end{aligned}
$$

**Proof.** Not proved in source. The book says: "(See Exercise 28.1)"

**Note (addendum).** Mathematical completion (omitted proof of (28.1)–(28.2)): Assume $K \ge 1$, $𝔼\Vert\widehat{\theta}\Vert^{2} \lt \infty$, unbiasedness $𝔼[\widehat{\theta}] = \theta$, and symmetric positive definiteness $𝑽 = \mathop{\mathrm{var}}\nolimits[\widehat{\theta}] = 𝔼[(\widehat{\theta} - \theta)(\widehat{\theta} - \theta)^{\prime}] \gt 0$ so $𝑽^{-1}$ exists (`hansen_2022_probabilitystatistics :: Theorem 15.1`). Substituting $𝑾 = 𝑽^{-1}$ into `Definition (28.2 weighted mean-squared error)` yields $\mathop{\mathrm{wmse}}\nolimits[\widehat{\theta}] = \mathop{\mathrm{tr}}\nolimits(𝔼[(\widehat{\theta} - \theta)(\widehat{\theta} - \theta)^{\prime}]𝑽^{-1}) = \mathop{\mathrm{tr}}\nolimits(𝑽𝑽^{-1}) = \mathop{\mathrm{tr}}\nolimits(𝑰 _ {K}) = K$, proving (28.1). For the deterministic zero estimator $\widetilde{\theta} = 0$, $\widetilde{\theta} - \theta = -\theta$ is non-random, so $\mathop{\mathrm{wmse}}\nolimits[\widetilde{\theta}] = 𝔼[(-\theta)^{\prime}𝑽^{-1}(-\theta)] = \theta^{\prime}𝑽^{-1}\theta = \lambda \ge 0$, proving (28.2) (with $\lambda = 0 \iff \theta = 0$ because $𝑽^{-1} \gt 0$).

**Note.** The book defers the proof to Exercise 28.1, which is marked UNVERIFIED (an exercise posed without a solution). Section 28.2 Model Selection. Source passage: Ch_28/Ch_28.md, lines 33-45; manuscript p. 871.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/ShrinkageRisk.lean#L16-L32)

---

### Definition (28.2 linear regression BIC AIC and CV)

**Depends on:** none

**Statement.**
We first list selection criteria for the linear regression model $Y=X^{\prime} \beta+e$ with $\sigma^{2}=𝔼\left[e^{2}\right]$ and a $k \times 1$ coefficient vector $\beta$. Let $\widehat{\beta}$ be the least squares estimator, $\widehat{e} _ {i}$ the least squares residual, and $\widehat{\sigma}^{2}=n^{-1} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}$ the variance estimator. The number of estimated parameters ( $\beta$ and $\sigma^{2}$ ) is $K=k+1$.

**Bayesian Information Criterion**

$$
    \mathrm{BIC}=n+n \log \left(2 \pi \widehat{\sigma}^{2}\right)+K \log (n) . \qquad (28.3)
$$

**Akaike Information Criterion**

$$
    \mathrm{AIC}=n+n \log \left(2 \pi \widehat{\sigma}^{2}\right)+2 K . \qquad (28.4)
$$

**Cross-Validation**

$$
    \mathrm{CV}=\sum _ {i=1}^{n} \widetilde{e} _ {i}^{2} \qquad (28.5)
$$

where $\widetilde{e} _ {i}$ are the least squares leave-one-out prediction errors.

**Note (addendum).** Mathematical completion: Algebraic well-posedness of (28.3)–(28.5) requires full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿) = k \le n$ so $\widehat{\beta} = (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀$ is unique, strictly positive residual variance $\widehat{\sigma}^{2} = n^{-1}\sum _ {i=1}^{n}\widehat{e} _ {i}^{2} \gt 0$ (requiring $𝒀 \notin \mathop{\mathrm{col}}\nolimits(𝑿)$, which holds $ℙ$-a.s. when $n \gt k$ and $𝒀 \mid 𝑿$ has a continuous conditional distribution) so $\log(2\pi\widehat{\sigma}^{2}) \in ℝ$ is finite, and leverage bounds $h _ {ii} = X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i} \lt 1$ for all $i = 1, \dots, n$ ($\iff \mathop{\mathrm{rank}}\nolimits(𝑿 _ {(-i)}) = k$) so every leave-one-out error $\widetilde{e} _ {i}$ is uniquely defined (`Theorem 3.7`). Equations (28.3)–(28.4) follow from substituting the concentrated Gaussian log-likelihood $\ell _ {n}(\widehat{\beta}, \widehat{\sigma}^{2}) = -\frac{n}{2}\log(2\pi\widehat{\sigma}^{2}) - \frac{n}{2}$ (`Result (5.5 maximized log-likelihood)`) into (28.6)–(28.7) with $K = k + 1$ counting $\sigma^{2}$ alongside $\beta \in ℝ^{k}$ (whereas Sections 28.4 and 28.10 treat $\sigma^{2}$ as known or drop constants invariant across linear models of common variance structure, writing $K$ for $k$).

**Note.** Summary definitions of BIC, AIC, and unscaled leave-one-out cross-validation (CV) for linear regression with $K=k+1$ estimated parameters ($\beta$ and $\sigma^2$). Section 28.8 defines the $n^{-1}$-scaled CV criterion. Section 28.2 Model Selection. Source passage: Ch_28/Ch_28.md, lines 63-83; manuscript p. 871-872.

---

### Definition (28.2 likelihood BIC and AIC)

**Depends on:** none

**Statement.**
We next list two commonly-used selection criteria for likelihood-based estimation. Let $f(y, \theta)$ be a parametric density with a $K \times 1$ parameter $\theta$. The likelihood $L _ {n}(\theta)=\prod _ {i=1}^{n} f\left(Y _ {i}, \theta\right)$ is the density evaluated at the observations. The maximum likelihood estimator $\widehat{\theta}$ maximizes $\ell _ {n}(\theta)=\log L _ {n}(\theta)$.

**Bayesian Information Criterion**

$$
    \mathrm{BIC}=-2 \ell _ {n}(\widehat{\theta})+K \log (n) . \qquad (28.6)
$$

**Akaike Information Criterion**

$$
    \mathrm{AIC}=-2 \ell _ {n}(\widehat{\theta})+2 K . \qquad (28.7)
$$

**Note (addendum).** Mathematical completion: Meaningful comparison of $\mathrm{BIC}$ or $\mathrm{AIC}$ across candidate parametric densities $f _ {m}(y, \theta _ {m})$ requires all densities to be Radon–Nikodym derivatives with respect to the *same* $\sigma$-finite dominating measure $\mu$ on the observation space (changing $\mu$ to $\widetilde{\mu}$ shifts $-2\ell _ {n}(\widehat{\theta})$ by $2\sum _ {i=1}^{n}\log\frac{d\widetilde{\mu}}{d\mu}(Y _ {i})$, so discrete mass functions and continuous Lebesgue densities, or densities of $Y _ {i}$ versus $\log Y _ {i}$ without the Jacobian $-2\sum _ {i=1}^{n}\log Y _ {i}$, cannot be compared directly), together with $n \ge 1$ and existence of a maximizer $\widehat{\theta} \in \mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta}\ell _ {n}(\theta)$ satisfying $0 \lt L _ {n}(\widehat{\theta}) \lt \infty$ ($\ell _ {n}(\widehat{\theta}) \in ℝ$).

**Note.** General parametric log-likelihood definitions of the Bayesian Information Criterion (BIC) and Akaike Information Criterion (AIC) with $K$ estimated parameters. Section 28.2 Model Selection. Source passage: Ch_28/Ch_28.md, lines 85-97; manuscript p. 872.

---

### Definition (28.3 Schwarz Criterion and marginal likelihood)

**Depends on:** Definition (28.2 likelihood BIC and AIC)

**Statement.**
The **Bayesian Information Criterion (BIC)**, also known as the **Schwarz Criterion**, was introduced by Schwarz (1978). It is appropriate for parametric models estimated by maximum likelihood and is used to select the model with the highest approximate probability of being the true model.

Let $\pi(\theta)$ be the prior density for $\theta$. The joint density of $Y$ and $\theta$ is $f(y, \theta) \pi(\theta)$. The marginal density of $Y$ is

$$
    p(y)=\int f(y, \theta) \pi(\theta) d \theta .
$$

The marginal density $p(Y)$ evaluated at the observations is known as the **marginal likelihood**.

**Note (addendum).** Mathematical completion: Let $(𝒴^{n}, 𝒜^{\otimes n}, \mu^{\otimes n})$ and $(\Theta, ℬ _ {\Theta}, \mathrm{Leb} _ {K})$ be $\sigma$-finite spaces and assume $(y, \theta) \mapsto f(y, \theta) \ge 0$ is $𝒜^{\otimes n} \otimes ℬ _ {\Theta}$-measurable with $\int _ {𝒴^{n}} f(y, \theta)\thinspace d\mu^{\otimes n}(y) = 1$ for all $\theta \in \Theta$ (`hansen_2022_probabilitystatistics :: Definition (16.2 marginal density)`). When $\pi : \Theta \to [0, \infty)$ is a proper prior density ($\int _ {\Theta} \pi(\theta)\thinspace d\theta = 1$), Tonelli's theorem gives $\int _ {𝒴^{n}} p(y)\thinspace d\mu^{\otimes n}(y) = 1$ and $0 \lt p(Y) \lt \infty$ almost surely under the marginal law $p(y)\thinspace d\mu^{\otimes n}(y)$. By contrast, when $\pi(\theta) \equiv C \gt 0$ is an improper flat prior on an unbounded space $\Theta = ℝ^{K}$ as in the proof of `Theorem 28.1`, $p(y)$ is no longer a normalized probability density over $y$ and $0 \lt p(Y) \lt \infty$ requires integrable likelihood $\int _ {ℝ^{K}} f(Y, \theta)\thinspace d\theta \lt \infty$ at the observed $Y$.

**Note.** Introduces the Bayesian Information Criterion (Schwarz Criterion) setting and defines the marginal density $p(y)$ and marginal likelihood $p(Y)$ under prior density $\pi(\theta)$. Section 28.3 Bayesian Information Criterion. Source passage: Ch_28/Ch_28.md, lines 103-111; manuscript p. 872.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Schwarz, Gideon (1978): “Estimating the dimension of a model,” *The Annals of Statistics*, 6, 461-464. · [DOI 10.1214/aos/1176344136](https://doi.org/10.1214/aos/1176344136)

---

### Theorem 28.1

**Depends on:** Definition (28.2 likelihood BIC and AIC), Definition (28.3 Schwarz Criterion and marginal likelihood)

**Regime.** Parametric likelihood model $f(y,\theta)$ with $K \times 1$ parameter $\theta$ satisfying standard maximum likelihood regularity conditions under a diffuse prior $\pi(\theta)$ as $n \to \infty$.

**Delivers.** Asymptotic expansion $-2\log p(Y) = -2\ell _ n(\widehat{\theta}) + K\log(n) + O(1)$ of the log marginal likelihood.

**Statement.**
**Theorem 28.1 Schwarz.** If the model $f(y, \theta)$ satisfies standard regularity conditions and the prior $\pi(\theta)$ is diffuse then

$$
    -2 \log p(Y)=-2 \ell _ {n}(\widehat{\theta})+K \log (n)+O(1)
$$

where the $O(1)$ term is bounded as $n \rightarrow \infty$.

**Referenced equations:**

$$
    \begin{aligned}
    \mathop{\mathrm{SSE}}\nolimits(\beta) & =\sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2} \cr
    & =\sum _ {i=1}^{n}\left(X _ {i}^{\prime} \widehat{\beta}+\widehat{e} _ {i}-X _ {i}^{\prime} \beta\right)^{2} \cr
    & =\sum _ {i=1}^{n} \widehat{e} _ {i}^{2}+(\widehat{\beta}-\beta)^{\prime}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)(\widehat{\beta}-\beta) \cr
    & =n \widehat{\sigma}^{2}+J^{0}(\beta) \qquad (8.21)
    \end{aligned}
$$

**Proof.**
We establish the theorem under the simplifying assumptions of the normal linear regression model with a $K \times 1$ coefficient vector $\beta$ and known variance $\sigma^{2}$. The likelihood function is

$$
    L _ {n}(\beta)=\left(2 \pi \sigma^{2}\right)^{-n / 2} \exp \left(-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}\right) .
$$

Evaluated at the MLE $\widehat{\beta}$ this equals

$$
    L _ {n}(\widehat{\beta})=\left(2 \pi \sigma^{2}\right)^{-n / 2} \exp \left(-\frac{\sum _ {i=1}^{n} \widehat{e} _ {i}^{2}}{2 \sigma^{2}}\right) . \qquad (28.32)
$$

Using (8.21) we can write

$$
    \begin{aligned}
    L _ {n}(\beta) & =\left(2 \pi \sigma^{2}\right)^{-n / 2} \exp \left(-\frac{1}{2 \sigma^{2}}\left(\sum _ {i=1}^{n} \mkern0mu \widehat{e} _ {i}^{2}+(\widehat{\beta}-\beta)^{\prime} 𝑿^{\prime} 𝑿(\widehat{\beta}-\beta)\right)\right) \cr
    & =L _ {n}(\widehat{\beta}) \exp \left(-\frac{1}{2 \sigma^{2}}(\widehat{\beta}-\beta)^{\prime} 𝑿^{\prime} 𝑿(\widehat{\beta}-\beta)\right) .
    \end{aligned}
$$

For a diffuse prior $\pi(\beta)=C$ the marginal likelihood is

$$
    \begin{aligned}
    p(Y) & =L _ {n}(\widehat{\beta}) \int \exp \left(-\frac{1}{2 \sigma^{2}}(\widehat{\beta}-\beta)^{\prime} 𝑿^{\prime} 𝑿(\widehat{\beta}-\beta)\right) C d \beta \cr
    & =L _ {n}(\widehat{\beta}) n^{-K / 2}\left(2 \pi \sigma^{2}\right)^{K / 2} \mathop{\mathrm{det}}\nolimits\left(\frac{1}{n} 𝑿^{\prime} 𝑿\right)^{-1 / 2} C
    \end{aligned}
$$

where the final equality is the multivariate normal integral. Rewriting and taking logs

$$
    \begin{aligned}
    -2 \log p(Y) & =-2 \log L _ {n}(\widehat{\beta})+K \log n-K \log \left(2 \pi \sigma^{2}\right)+\log \mathop{\mathrm{det}}\nolimits\left(\frac{1}{n} 𝑿^{\prime} 𝑿\right)+\log C \cr
    & =-2 \ell _ {n}(\widehat{\beta})+K \log n+O(1) .
    \end{aligned}
$$

This is the theorem.

**Note (addendum).** Mathematical completion (printed Gaussian case and general Laplace-approximation proof of Schwarz (1978)): (1) *In the printed normal-regression proof*: finiteness of the Gaussian integral requires $\sigma^{2} \gt 0$, $C \gt 0$, and $\mathop{\mathrm{rank}}\nolimits(𝑿) = K \le n$ ($𝑿^{\prime}𝑿 \gt 0$); taking $-2\log p(Y)$ yields $-2\log C$ rather than the printed $+\log C$, and boundedness of $\log\det(n^{-1}𝑿^{\prime}𝑿)$ requires $0 \lt \liminf _ {n\to\infty}\lambda _ {\min}(n^{-1}𝑿^{\prime}𝑿) \le \limsup _ {n\to\infty}\lambda _ {\max}(n^{-1}𝑿^{\prime}𝑿) \lt \infty$ (or $n^{-1}𝑿^{\prime}𝑿 \xrightarrow{p} 𝑸 _ {XX} \gt 0$, giving $O _ {p}(1)$ rather than deterministic $O(1){}$). (2) *General parametric MLE proof* (Schwarz (1978); cf. van der Vaart (1998, Theorem 10.1) and `hansen_2022_probabilitystatistics :: Theorem 16.2` for the posterior localization only, since both are Bernstein–von Mises results): Let $\Theta \subseteq ℝ^{K}$, assume $\widehat{\theta} \xrightarrow{p} \theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ satisfies $\nabla\ell _ {n}(\widehat{\theta}) = 0$ w.p.a. 1, let $\pi$ be a proper prior ($\int _ {\Theta}\pi(\theta)\thinspace d\theta = 1$) continuous at $\theta _ {0}$ with $\pi(\theta _ {0}) \gt 0$, assume $\ell _ {n}$ is $C^{2}$ on $B(\theta _ {0}, 2\delta) \subset \Theta$ with $\sup _ {\Vert\theta - \theta _ {0}\Vert \le 2\delta}\Vert-n^{-1}\nabla^{2}\ell _ {n}(\theta) - 𝑯 _ {0}\Vert \xrightarrow{p} 0$ for $𝑯 _ {0} \gt 0$ ($\lambda _ {0} := \lambda _ {\min}(𝑯 _ {0}) \gt 0$), and assume outer likelihood separation $\sup _ {\theta \in \Theta : \Vert\theta - \theta _ {0}\Vert \ge \delta/2}(\ell _ {n}(\theta) - \ell _ {n}(\widehat{\theta})) \le -n\varepsilon _ {\delta}$ w.p.a. 1 ($\varepsilon _ {\delta} \gt 0$). Splitting $p(Y) = \int _ {\Theta}e^{\ell _ {n}(\theta)}\pi(\theta)\thinspace d\theta$ at $B(\widehat{\theta}, \delta)$, on $\lbrace\Vert\widehat{\theta} - \theta _ {0}\Vert \lt \delta/2\rbrace$ the outer integral is at most $e^{\ell _ {n}(\widehat{\theta}) - n\varepsilon _ {\delta}}\int _ {\Theta}\pi(\theta)\thinspace d\theta = e^{\ell _ {n}(\widehat{\theta})}o _ {p}(n^{-K/2})$. On $B(\widehat{\theta}, \delta)$, substituting $\zeta = \sqrt{n}(\theta - \widehat{\theta})$ ($d\theta = n^{-K/2}\thinspace d\zeta$) and expanding around $\widehat{\theta}$ ($\nabla\ell _ {n}(\widehat{\theta}) = 0$) gives $\ell _ {n}(\widehat{\theta} + n^{-1/2}\zeta) - \ell _ {n}(\widehat{\theta}) = -\frac{1}{2}\zeta^{\prime}(-n^{-1}\nabla^{2}\ell _ {n}(\theta _ {n}^{\ast}))\zeta \xrightarrow{p} -\frac{1}{2}\zeta^{\prime}𝑯 _ {0}\zeta$, dominated w.p.a. 1 on $\lbrace\Vert\zeta\Vert \lt \delta\sqrt{n}\rbrace$ by $\bar{\pi}e^{-\lambda _ {0}\Vert\zeta\Vert^{2}/4} \in L^{1}(ℝ^{K})$, where $\bar{\pi} := \sup _ {\Vert\theta - \theta _ {0}\Vert \lt 2\delta}\pi(\theta) \lt \infty$ is assumed in addition (continuity at $\theta _ {0}$ alone does not bound $\pi$ on the whole ball). By the Dominated Convergence Theorem along a.s.-convergent subsequences, $\int _ {\Vert\zeta\Vert \lt \delta\sqrt{n}} e^{\ell _ {n}(\widehat{\theta} + n^{-1/2}\zeta) - \ell _ {n}(\widehat{\theta})}\pi(\widehat{\theta} + n^{-1/2}\zeta)\thinspace d\zeta \xrightarrow{p} \pi(\theta _ {0})(2\pi)^{K/2}\det(𝑯 _ {0})^{-1/2} \gt 0$, whence $-2\log p(Y) = -2\ell _ {n}(\widehat{\theta}) + K\log n - K\log(2\pi) + \log\det(𝑯 _ {0}) - 2\log\pi(\theta _ {0}) + o _ {p}(1) = -2\ell _ {n}(\widehat{\theta}) + K\log n + O _ {p}(1)$. Notice this fails if $\pi(\theta _ {0}) = 0$ or at singular points where $\det(𝑯 _ {0}) = 0$.

**Note.** The proof in Section 28.32 establishes the expansion in the special case of the normal linear regression model with known error variance $\sigma^2$ and constant improper prior $\pi(\beta)=C$. Section 28.3 Bayesian Information Criterion. Source passage: Ch_28/Ch_28.md, lines 115-121; proof lines 1555-1594; manuscript p. 872.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Schwarz, Gideon (1978): “Estimating the dimension of a model,” *The Annals of Statistics*, 6, 461-464. · [DOI 10.1214/aos/1176344136](https://doi.org/10.1214/aos/1176344136) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/Schwarz.lean#L421-L440). Proved: the approximation, given the curvature of the likelihood near its maximum and the concentration of the posterior there. Not proved: that standard regularity conditions give these inputs. Also: [`theorem_28_1_general`](../../../lean/Hansen_METRICS/Ch28/Schwarz.lean#L360-L418), [`theorem_28_1`](../../../lean/Hansen_METRICS/Ch28/Schwarz.lean#L298-L357)

---

### Result (28.3 BIC as approximate Bayes model selection)

**Depends on:** Definition (28.2 likelihood BIC and AIC), Definition (28.3 Schwarz Criterion and marginal likelihood), Theorem 28.1

**Regime.** Candidate parametric models with equal prior model probabilities under the regularity conditions of Theorem 28.1.

**Delivers.** Equivalence between selecting the model with highest approximate posterior probability (marginal likelihood) and minimizing BIC.

**Statement.**
Finding the model with highest marginal likelihood is the same as finding the model with lowest value of $-2 \log p(Y)$. Theorem 28.1 shows that the latter approximately equals the BIC. BIC selection picks the model with the lowest ${ }^{1}$ value of BIC. Thus BIC selection is approximate Bayes selection.

The above discussion concerned two models but applies to any number of models. BIC selection picks the model with the smallest BIC. For implementation you simply estimate each model, calculate its BIC, and compare.

**Referenced equations:**

$$
    \mathrm{BIC}=-2 \ell _ {n}(\widehat{\theta})+K \log (n) . \qquad (28.6)
$$

**Proof.**
Now suppose that we have two models $ℳ _ {1}$ and $ℳ _ {2}$ which have marginal likelihoods $p _ {1}(Y)$ and $p _ {2}(Y)$. Assume that both models have equal prior probability. Bayes Theorem states that the probability that a model is true given the data is proportional to its marginal likelihood. Specifically

$$
    \begin{aligned}
    ℙ\left[ℳ _ {1} \mid Y\right] & =\frac{p _ {1}(Y)}{p _ {1}(Y)+p _ {2}(Y)} \cr
    ℙ\left[ℳ _ {2} \mid Y\right] & =\frac{p _ {2}(Y)}{p _ {1}(Y)+p _ {2}(Y)} .
    \end{aligned}
$$

Bayes selection picks the model with highest probability. Thus if $p _ {1}(Y)\gt p _ {2}(Y)$ we select $ℳ _ {1}$. If $p _ {1}(Y)\lt p _ {2}(Y)$ we select $ℳ _ {2}$.

**Note (addendum).** Mathematical completion: For $M \ge 2$ candidate models $ℳ _ {1}, \dots, ℳ _ {M}$ dominated by a common measure $\mu^{\otimes n}$ with equal prior probabilities $ℙ[ℳ _ {m}] = 1/M$ and *proper* within-model priors $\int _ {\Theta _ {m}}\pi _ {m}(\theta _ {m})\thinspace d\theta _ {m} = 1$ ($\pi _ {m}(\theta _ {m,0}) \gt 0$) satisfying $0 \lt \sum _ {m=1}^{M}p _ {m}(Y) \lt \infty$ (`hansen_2022_probabilitystatistics :: Definition (16.11 posterior model probability)`), Bayes' rule gives $ℙ[ℳ _ {m} \mid Y] = p _ {m}(Y)/\sum _ {j=1}^{M}p _ {j}(Y)$, so $\mathop{\mathrm{argmax}}\nolimits _ {m}ℙ[ℳ _ {m} \mid Y] = \mathop{\mathrm{argmin}}\nolimits _ {m}(-2\log p _ {m}(Y))$. Two qualifications govern the BIC approximation $-2\log p _ {m}(Y) = \mathrm{BIC} _ {m} + R _ {m,n}$ with $R _ {m,n} = O _ {p}(1)$: (1) improper flat priors $\pi _ {m}(\theta _ {m}) = C _ {m}$ cannot be used directly in Bayes factors across distinct dimensions $K _ {1} \ne K _ {2}$ because $p _ {1}(Y)/p _ {2}(Y) \propto C _ {1}/C _ {2}$ is arbitrary (the Bartlett–Lindley paradox); and (2) dropping $R _ {m,n} = O _ {p}(1)$ leaves the selected model unchanged w.p.a. 1 whenever $\vert\mathrm{BIC} _ {m} - \mathrm{BIC} _ {j}\vert \xrightarrow{p} \infty$ (e.g., when KLICs or dimensions $K _ {m} \ne K _ {j}$ differ), whereas when two models have $\vert\mathrm{BIC} _ {m} - \mathrm{BIC} _ {j}\vert = O _ {p}(1)$ (equal dimension and equal KLIC, or Pitman local alternatives), $R _ {m,n} - R _ {j,n}$ affects the exact posterior odds.

**Note.** The two-model Bayes' Theorem derivation appears immediately before the stated conclusion. Footnote 1 notes that when BIC is negative, selecting the lowest value means taking the most negative value. Section 28.3 Bayesian Information Criterion. Source passage: Ch_28/Ch_28.md, lines 148-150; proof lines 137-146; manuscript p. 873.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/Schwarz.lean#L479-L501). Also: [`result_28_3_bic_approximate_bayes_model`](../../../lean/Hansen_METRICS/Ch28/Schwarz.lean#L443-L476)

---

### Definition (28.4 Kullback-Leibler information criterion and target T)

**Depends on:** none

**Statement.**
The **Akaike Information Criterion (AIC)** was introduced by Akaike (1973). It is used to select the model whose estimated density is closest to the true density. It is designed for parametric models estimated by maximum likelihood.

Let $\widehat{f}(y)$ be an estimator of the unknown true density $g(y)$ of the observation vector $Y=\left(Y _ {1}, \ldots, Y _ {n}\right)$. For example, the normal linear regression estimate of $g(y)$ is $\widehat{f}(y)=\prod _ {i=1}^{n} \phi _ {\widehat{\sigma}}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta}\right)$.

To measure the distance between the two densities $g$ and $\widehat{f}$ Akaike used the **Kullback-Leibler information criterion (KLIC)**

$$
    \mathop{\mathrm{KLIC}}\nolimits(g, f)=\int g(y) \log \left(\frac{g(y)}{f(y)}\right) d y .
$$

This is random as it depends on the estimator $\widehat{f}$. Akaike proposed the expected KLIC distance

$$
    𝔼[\mathop{\mathrm{KLIC}}\nolimits(g, \widehat{f})]=\int g(y) \log (g(y)) d y-𝔼\left[\int g(y) \log (\widehat{f}(y)) d y\right] . \qquad (28.8)
$$

The first term in (28.8) does not depend on the model. So minimization of expected KLIC distance is minimization of the second term. Multiplied by 2 (similarly to the BIC) this is

$$
    T=-2 𝔼\left[\int g(y) \log (\widehat{f}(y)) d y\right] . \qquad (28.9)
$$

The expectation is over the random estimator $\widehat{f}$.

An alternative interpretation is to notice that the integral in (28.9) is an expectation over $Y$ with respect to the true data density $g(y)$. Thus we can write (28.9) as

$$
    T=-2 𝔼[\log (\widehat{f}(\widetilde{Y}))] \qquad (28.10)
$$

where $\widetilde{Y}$ is an independent copy of $Y$. The key to understand this expression is that both the estimator $\widehat{f}$ and the evaluation points $\widetilde{Y}$ are random and independent. $T$ is the expected log-likelihood fit using the estimated model $\widehat{f}$ of an out-of-sample realization $\widetilde{Y}$. Thus $T$ can be interpreted as an expected predictive log likelihood. Models with low values of $T$ have good fit based on the out-of-sample log-likelihood.

**Note (addendum).** Mathematical completion: Let $g$ and $\widehat{f}$ be densities with respect to a common $\sigma$-finite measure $\mu$ on $(𝒴^{n}, 𝒜^{\otimes n})$. Finite well-posedness of (28.8)–(28.10) requires finite differential entropy $\int _ {𝒴^{n}} g(y)\vert\log g(y)\vert\thinspace d\mu(y) \lt \infty$, strict positivity $\widehat{f}(\widetilde{Y}) \gt 0$ $(P _ {Y} \otimes P _ {\widetilde{Y}})$-a.s. (if $P _ {\widetilde{Y}}(\lbrace\tilde{y} : \widehat{f}(\tilde{y}) = 0\rbrace) \gt 0$ with positive $P _ {Y}$-probability, then $𝔼[\mathop{\mathrm{KLIC}}\nolimits(g, \widehat{f})] = +\infty$ and $T = +\infty$), and integrability $𝔼\vert\log\widehat{f}(\widetilde{Y})\vert \lt \infty$ so Fubini's theorem justifies rewriting the iterated integral $-2𝔼 _ {Y}[\int g(\tilde{y})\log\widehat{f}(\tilde{y})\thinspace d\mu(\tilde{y})]$ in (28.9) as the joint expectation $-2𝔼 _ {Y,\widetilde{Y}}[\log\widehat{f}(\widetilde{Y})]$ in (28.10) for $\widetilde{Y} \stackrel{d}{=} Y$ independent of $Y$. Moreover, strict concavity of $\log$ implies $\mathop{\mathrm{KLIC}}\nolimits(g, f) \ge 0$ with equality if and only if $f = g$ $\mu$-a.e. (`hansen_2022_probabilitystatistics :: Theorem 10.2`).

**Note.** Defines the Kullback-Leibler information criterion $\mathop{\mathrm{KLIC}}\nolimits(g,f)$ (non-negative by Jensen's inequality), expected KLIC distance, and Akaike's out-of-sample predictive log-likelihood target $T$. Section 28.4 Akaike Information Criterion for Regression. Source passage: Ch_28/Ch_28.md, lines 156-164, 183-203; manuscript p. 873-874.

**Note (references).** (1) Akaike, Hirotugu (1973). “Information theory and an extension of the maximum likelihood principle,” in B. Petrov and F. Csaki (editors), *Second International Symposium on Information Theory*, 267-281. Akademiai Kiado. · [Reprint DOI 10.1007/978-1-4612-1694-0_15](https://doi.org/10.1007/978-1-4612-1694-0_15) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Definition (28.4 normal linear regression log-likelihood and idealized target T0)

**Depends on:** Definition (28.4 Kullback-Leibler information criterion and target T)

**Statement.**
To gain further understanding we consider the simple case of the normal linear regression model with $K$ regressors. The log density of the model for the observations is

$$
    \log f(Y, 𝑿, \theta)=-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2} . \qquad (28.11)
$$

The expected value at the true parameter values is $-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{n}{2}$. This means that the idealized value of $T$ is $T _ {0}=n \log \left(2 \pi \sigma^{2}\right)+n$. This would be the value obtained if there were no estimation error.

**Referenced equations:**

$$
    T=-2 𝔼\left[\int g(y) \log (\widehat{f}(y)) d y\right] . \qquad (28.9)
$$

**Note (addendum).** Mathematical completion: Assuming $\sigma^{2} \gt 0$, evaluating the Gaussian working log-likelihood (28.11) at the true slope vector $\beta$ and known $\sigma^{2}$ gives $𝔼[\log f(Y, 𝑿, \theta)] = -\frac{n}{2}\log(2\pi\sigma^{2}) - \frac{1}{2\sigma^{2}}\sum _ {i=1}^{n}𝔼[(Y _ {i} - X _ {i}^{\prime}\beta)^{2}] = -\frac{n}{2}\log(2\pi\sigma^{2}) - \frac{n}{2}$ (hence $T _ {0} = -2𝔼[\log f(Y, 𝑿, \theta)] = n\log(2\pi\sigma^{2}) + n$) whenever $𝔼[(Y _ {i} - X _ {i}^{\prime}\beta)^{2}] = \sigma^{2}$ for all $i = 1, \dots, n$—in particular, neither normality nor independence of the true errors $e _ {i} = Y _ {i} - X _ {i}^{\prime}\beta$ is required for $T _ {0}$.

**Note.** Defines the normal linear regression log-density (28.11) with $K$ regressors and the idealized no-estimation-error KLIC benchmark $T _ 0=n\log(2\pi\sigma^2)+n$. Section 28.4 Akaike Information Criterion for Regression. Source passage: Ch_28/Ch_28.md, lines 205-211; manuscript p. 874.

---

### Theorem 28.2

**Depends on:** Definition (28.2 likelihood BIC and AIC), Definition (28.4 Kullback-Leibler information criterion and target T), Definition (28.4 normal linear regression log-likelihood and idealized target T0)

**Regime.** Estimated normal linear regression model with $K$ regressors and known variance $\sigma^2$; true data-generating density $g(y)$ is conditionally homoskedastic linear regression with variance $\sigma^2$.

**Delivers.** Exact finite-sample identities $T=T _ 0+K$ and $𝔼[-2\ell _ n(\widehat{\theta})]=T _ 0-K$.

**Statement.**
**Theorem 28.2** Suppose $\widehat{f}(y)$ is an estimated normal linear regression model with $K$ regressors and a known variance $\sigma^{2}$. Suppose that the true density $g(y)$ is a conditionally homoskedastic regression with variance $\sigma^{2}$. Then

$$
    \begin{aligned}
    T & =n \log \left(2 \pi \sigma^{2}\right)+n+K=T _ {0}+K  \qquad (28.12)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[-2 \ell _ {n}(\widehat{\theta})\right] & =n \log \left(2 \pi \sigma^{2}\right)+n-K=T _ {0}-K . \qquad (28.13)
    \end{aligned}
$$

**Referenced equations:**

$$
    T=-2 𝔼\left[\int g(y) \log (\widehat{f}(y)) d y\right] . \qquad (28.9)
$$

$$
    \log f(Y, 𝑿, \theta)=-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2} . \qquad (28.11)
$$

**Proof.**
From (28.11)

$$
    \begin{aligned}
    \int g(y) \log f(y, \widehat{\theta}) d y & =-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n} \int\left(y-X _ {i}^{\prime} \widehat{\beta}\right)^{2} g\left(y \mid X _ {i}\right) d y \cr
    & =-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}} \sum _ {i=1}^{n}\left(\sigma^{2}+(\widehat{\beta}-\beta)^{\prime} X _ {i} X _ {i}^{\prime}(\widehat{\beta}-\beta)\right) \cr
    & =-\frac{n}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{n}{2}-\frac{1}{2 \sigma^{2}} 𝒆^{\prime} 𝑷 𝒆 .
    \end{aligned}
$$

Thus

$$
    T=-2 𝔼\left[\int g(y) \log \widehat{f}(y) d y\right]=n \log \left(2 \pi \sigma^{2}\right)+n+\frac{1}{\sigma^{2}} 𝔼\left[𝒆^{\prime} 𝑷 𝒆\right]=n \log \left(2 \pi \sigma^{2}\right)+n+K .
$$

This is (28.12). The final equality holds under the assumption of conditional homoskedasticity.

Evaluating (28.11) at $\widehat{\beta}$ we obtain the log likelihood

$$
    -2 \ell _ {n}(\widehat{\beta})=n \log \left(2 \pi \sigma^{2}\right)+\frac{1}{\sigma^{2}} \sum _ {i=1}^{n} \widehat{e} _ {i}^{2}=n \log \left(2 \pi \sigma^{2}\right)+\frac{1}{\sigma^{2}} 𝒆^{\prime} 𝑴 𝒆 .
$$

This has expectation

$$
    -𝔼\left[2 \ell _ {n}(\widehat{\beta})\right]=n \log \left(2 \pi \sigma^{2}\right)+\frac{1}{\sigma^{2}} 𝔼\left[𝒆^{\prime} 𝑴 𝒆\right]=n \log \left(2 \pi \sigma^{2}\right)+n-K .
$$

This is (28.13). The final equality holds under conditional homoskedasticity.

**Note (addendum).** Mathematical completion: Both identities (28.12) and (28.13) require four conditions left implicit in the statement: (i) $\sigma^{2} \gt 0$ and full column rank $ℙ[\mathop{\mathrm{rank}}\nolimits(𝑿) = K] = 1$ ($K \le n$) so $𝑷 = 𝑿(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}$ and $𝑴 = 𝑰 _ {n} - 𝑷$ exist with $\mathop{\mathrm{tr}}\nolimits(𝑷) = K$ and $\mathop{\mathrm{tr}}\nolimits(𝑴) = n - K$; (ii) *correct linear conditional-mean specification* $𝔼[𝒀 \mid 𝑿] = 𝑿\beta$ (if instead $𝔼[𝒀 \mid 𝑿] = 𝒎 \ne 𝑿\beta$, then $(\widehat{\beta} - \beta)$ is replaced by $\widehat{𝒎} - 𝒎 = -𝑴𝒎 + 𝑷𝒆$, adding the positive omitted-variable bias $\sigma^{-2}𝔼[𝒎^{\prime}𝑴𝒎] \gt 0$ to *both* $T$ and $𝔼[-2\ell _ {n}(\widehat{\theta})]$ and falsifying (28.12)–(28.13), although the difference $T - 𝔼[-2\ell _ {n}(\widehat{\theta})] = 2K$ still cancels!); (iii) *conditional cross-observation uncorrelatedness* $𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ (not merely marginal $𝔼[e _ {i}^{2} \mid X _ {i}] = \sigma^{2}$), so $𝔼[𝒆^{\prime}𝑷𝒆 \mid 𝑿] = \mathop{\mathrm{tr}}\nolimits(𝑷𝔼[𝒆𝒆^{\prime} \mid 𝑿]) = \sigma^{2}K$; and (iv) *same-design out-of-sample evaluation* holding $𝑿$ fixed in $\int g(y \mid 𝑿)\log f(y, 𝑿, \widehat{\theta})\thinspace dy$ (if out-of-sample covariates $\widetilde{𝑿}$ are redrawn i.i.d. independently of $𝑿$, $𝔼[\mathop{\mathrm{tr}}\nolimits((𝑿^{\prime}𝑿)^{-1}\widetilde{𝑿}^{\prime}\widetilde{𝑿})] \gt K$ in finite samples). Under conditional heteroskedasticity $𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \boldsymbol{\Sigma} = \mathop{\mathrm{diag}}\nolimits(\sigma _ {1}^{2}, \dots, \sigma _ {n}^{2})$ with $\bar{\sigma}^{2} = n^{-1}\sum _ {i=1}^{n}\sigma _ {i}^{2} = \sigma^{2}$, $𝔼[𝒆^{\prime}𝑷𝒆 \mid 𝑿] = \sum _ {i=1}^{n}h _ {ii}\sigma _ {i}^{2}$ and $𝔼[𝒆^{\prime}𝑴𝒆 \mid 𝑿] = n\sigma^{2} - \sum _ {i=1}^{n}h _ {ii}\sigma _ {i}^{2}$, so $T - 𝔼[-2\ell _ {n}(\widehat{\theta}) \mid 𝑿] = \frac{2}{\sigma^{2}}\sum _ {i=1}^{n}h _ {ii}\sigma _ {i}^{2} \ne 2K$ whenever leverage $h _ {i i}$ covaries with $\sigma _ {i}^{2}$.

**Note.** Section 28.4 Akaike Information Criterion for Regression. Source passage: Ch_28/Ch_28.md, lines 215-227; proof lines 1596-1626; manuscript p. 874.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/FiniteSampleRisk.lean#L86-L177)

---

### Theorem 28.3

**Depends on:** Definition (28.2 likelihood BIC and AIC), Definition (28.4 Kullback-Leibler information criterion and target T), Theorem 28.2

**Regime.** Conditional homoskedastic linear regression with $K$ regressors and known error variance $\sigma^2$; inherited: Theorem 28.2.

**Delivers.** Exact finite-sample unbiasedness $𝔼[\mathrm{AIC}]=T$ of AIC for the expected predictive log-likelihood target $T$.

**Statement.**
**Theorem 28.3** Under the assumptions of Theorem 28.2, $𝔼[\mathrm{AIC}]=T$. AIC is thus an unbiased estimator of $T$.

**Referenced equations:**

$$
    \mathrm{AIC}=n+n \log \left(2 \pi \widehat{\sigma}^{2}\right)+2 K . \qquad (28.4)
$$

$$
    \mathrm{AIC}=-2 \ell _ {n}(\widehat{\theta})+2 K . \qquad (28.7)
$$

$$
    \begin{aligned}
    T & =n \log \left(2 \pi \sigma^{2}\right)+n+K=T _ {0}+K  \qquad (28.12)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[-2 \ell _ {n}(\widehat{\theta})\right] & =n \log \left(2 \pi \sigma^{2}\right)+n-K=T _ {0}-K . \qquad (28.13)
    \end{aligned}
$$

**Proof.**
Expression (28.13) shows the converse story. It shows that the sample log-likelihood function is smaller than the idealized value $T _ {0}$ by $K$. This is the cost of in-sample over-fitting. The sample log-likelihood is an in-sample measure of fit and therefore understates the population log-likelihood. The two expressions together show that the expected sample log-likelihood is smaller than the target value $T$ by ${2} K$. This is the combined cost of over-fitting and parameter estimation.

Combining these expressions we can suggest an unbiased estimator for $T$. In the normal regression model we use (28.4). Since $n \log (2 \pi)+n$ does not vary across models it are often omitted. Thus for linear regression it is common to use the definition $\mathrm{AIC}=n \log \left(\widehat{\sigma}^{2}\right)+2 K$.

**Note (addendum).** The motivating text in Section 28.4 cites the unknown-variance regression formula (28.4), $\mathrm{AIC}=n+n\log(2\pi\widehat{\sigma}^2)+2K$, before stating that $𝔼[\mathrm{AIC}]=T$ under the assumptions of Theorem 28.2. Because Theorem 28.2 treats $\sigma^2$ as known and evaluates $-2\ell _ n(\widehat{\theta})=n\log(2\pi\sigma^2)+\sigma^{-2}\sum _ {i=1}^n\widehat{e} _ i^2$, exact unbiasedness $𝔼[\mathrm{AIC}]=T$ holds for the likelihood formula $\mathrm{AIC}=-2\ell _ n(\widehat{\theta})+2K$ of (28.7) rather than (28.4) (for which $𝔼[\log(\widehat{\sigma}^2)]\lt\log(\sigma^2)$ by Jensen's inequality).

**Note (addendum).** Mathematical completion: Complementing the addendum distinguishing known-variance $\mathrm{AIC} = -2\ell _ {n}(\widehat{\theta}) + 2K$ of (28.7) from unknown-variance (28.4): (1) For known $\sigma^{2} \gt 0$, $ℙ[\mathop{\mathrm{rank}}\nolimits(𝑿) = K] = 1$, $𝔼[𝒆 \mid 𝑿] = 0$, and $𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \sigma^{2}𝑰 _ {n}$, unbiasedness $𝔼[-2\ell _ {n}(\widehat{\beta}) + 2K] = T$ actually holds for *any* integrable conditional mean $𝒎 = 𝔼[𝒀 \mid 𝑿]$ ($𝔼\Vert 𝒎\Vert^{2} \lt \infty$), even when $𝑴𝒎 \ne 0$ (misspecified linear regression!), because $T = T _ {0} + \sigma^{-2}𝔼[𝒎^{\prime}𝑴𝒎] + K$ and $𝔼[-2\ell _ {n}(\widehat{\beta})] = T _ {0} + \sigma^{-2}𝔼[𝒎^{\prime}𝑴𝒎] - K$ share the identical misspecification term $\sigma^{-2}𝔼[𝒎^{\prime}𝑴𝒎]$. (2) When $\sigma^{2}$ is unknown and estimated by $\widehat{\sigma}^{2} = n^{-1}\widehat{𝒆}^{\prime}\widehat{𝒆}$ under exact conditional normality $𝒆 \mid 𝑿 \sim \mathrm{N}(0, \sigma^{2}𝑰 _ {n})$ with $𝑴𝒎 = 0$ and $n \gt k + 2$ ($K = k + 1$ total parameters), independence of $\widehat{\beta}$ and $n\widehat{\sigma}^{2}/\sigma^{2} \sim \chi _ {n-k}^{2}$ (`Theorem 5.6` and `Theorem 5.7`) with $𝔼[\sigma^{2}/\widehat{\sigma}^{2}] = \frac{n}{n - k - 2}$ yields $T - 𝔼[-2\ell _ {n}(\widehat{\beta}, \widehat{\sigma}^{2})] = n(\frac{n}{n - k - 2}(1 + \frac{k}{n}) - 1) = \frac{2n(k + 1)}{n - k - 2} = 2K + \frac{2K(K + 1)}{n - K - 1}$, motivating the finite-sample bias-corrected criterion $\mathrm{AIC} _ {c} = -2\ell _ {n}(\widehat{\theta}) + \frac{2nK}{n - K - 1}$ of Hurvich and Tsai (1989, Theorem 1), whose bias relative to $\mathrm{AIC}$ is $O(n^{-1})$ for fixed $K$.

**Note.** The argument appears in the two paragraphs preceding the statement box, combining (28.12) and (28.13) from Theorem 28.2 so that adding ${2}K$ to $-2\ell _ n(\widehat{\theta})$ yields expectation $T$. Section 28.4 Akaike Information Criterion for Regression. Source passage: Ch_28/Ch_28.md, lines 241-241; proof lines 233-235; manuscript p. 875.

**Note (references).** (1) Hurvich, Clifford M. and Chih-Ling Tsai (1989): “Regression and time series model selection in small samples,” *Biometrika*, 76, 297-307. · [DOI 10.1093/biomet/76.2.297](https://doi.org/10.1093/biomet/76.2.297)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/FiniteSampleRisk.lean#L179-L199). Also: [`theorem_28_3_misspecified`](../../../lean/Hansen_METRICS/Ch28/FiniteSampleRisk.lean#L255-L338)

---

[Next part](part_02.md)
