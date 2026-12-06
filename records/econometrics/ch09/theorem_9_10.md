[Econometrics: records](../README.md) / [`ch09`](README.md)

### Theorem 9.10

**Depends on:** Definition (9.22 local alternatives), Definition (9.22 asymptotic local power), Definition (9.2 absolute t-statistic), Assumption 7.2, Assumption 7.3, Assumption 7.4

**Regime.** i.i.d. observations, finite fourth moments, nonsingular regressor moment matrix, differentiable full-rank restriction and positive definite restriction covariance, scalar local alternatives at the inverse-square-root sample-size rate, inherited: Assumptions 7.2, 7.3 and 7.4.

**Delivers.** A shifted standard normal limit and the asymptotic local power of one- and two-sided t-tests.

**Statement.**
**Theorem 9.10** Under Assumptions 7.2, 7.3, 7.4, and $\theta _ {n}=r\left(\beta _ {n}\right)=r _ {0}+n^{-1 / 2} h$, then

$$
    T\left(\theta _ {0}\right)=\frac{\widehat{\theta}-\theta _ {0}}{s(\widehat{\theta})} \underset{d}{\longrightarrow} Z+\delta
$$

where $Z \sim \mathrm{\nobreakspace N}(0,1)$ and $\delta=h / \sqrt{V _ {\theta}}$. For $c$ such that $\Phi(c)=1-\alpha$,

$$
    ℙ\left[T\left(\theta _ {0}\right)\gt c\right] \longrightarrow \Phi(\delta-c) .
$$

Furthermore, for $c$ such that $\Phi(c)=1-\alpha / 2$,

$$
    ℙ\left[\left\vert T\left(\theta _ {0}\right)\right\vert\gt c\right] \longrightarrow \Phi(\delta-c)+\Phi(-\delta-c) .
$$

**Referenced equations:**

$$
    \theta _ {n}=r\left(\beta _ {n}\right)=\theta _ {0}+n^{-1 / 2} h \qquad (9.17)
$$

**Proof.**
To evaluate the asymptotic distribution of the test statistic we start by examining the scaled estimator centered at the hypothesized value $\theta _ {0}$. Breaking it into a term centered at the true value $\theta _ {n}$ and a remainder we find

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right)=\sqrt{n}\left(\widehat{\theta}-\theta _ {n}\right)+\sqrt{n}\left(\theta _ {n}-\theta _ {0}\right)=\sqrt{n}\left(\widehat{\theta}-\theta _ {n}\right)+h
$$

where the second equality is (9.17). The first term is asymptotically normal:

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {n}\right) \underset{d}{\longrightarrow} \sqrt{V _ {\theta}} Z
$$

where $Z \sim \mathrm{\nobreakspace N}(0,1)$. Therefore

$$
    \sqrt{n}\left(\widehat{\theta}-\theta _ {0}\right) \xrightarrow[d]{ } \sqrt{V _ {\theta}} Z+h \sim \mathrm{\nobreakspace N}\left(h, V _ {\theta}\right) .
$$

This asymptotic distribution depends continuously on the localizing parameter $h$.

Applied to the t statistic we find

$$
    T=\frac{\widehat{\theta}-\theta _ {0}}{s(\widehat{\theta})} \underset{d}{\longrightarrow} \frac{\sqrt{V _ {\theta}} Z+h}{\sqrt{V _ {\theta}}} \sim Z+\delta \qquad (9.18)
$$

where $\delta=h / \sqrt{V _ {\theta}}$. This generalizes Theorem 9.1 (which assumes $ℍ _ {0}$ is true) to allow for local alternatives of the form (9.17).

Consider a t-test of $ℍ _ {0}$ against the one-sided alternative $ℍ _ {1}: \theta\gt\theta _ {0}$ which rejects $ℍ _ {0}$ for $T\gt c$ where $\Phi(c)=1-\alpha$. The **asymptotic local power** of this test is the limit (as the sample size diverges) of the rejection probability under the local alternative (9.17)

$$
    \begin{aligned}
    \lim _ {n \rightarrow \infty} ℙ\left[\text { Reject } ℍ _ {0}\right] & =\lim _ {n \rightarrow \infty} ℙ[T\gt c] \cr
    & =ℙ[Z+\delta\gt c] \cr
    & =1-\Phi(c-\delta) \cr
    & =\Phi(\delta-c) \cr
    & \stackrel{\text { def }}{=} \pi(\delta) .
    \end{aligned}
$$

We call $\pi(\delta)$ the **asymptotic local power function**.

The analysis of a two-sided t test is similar. (9.18) implies that

$$
    T=\left\vert\frac{\widehat{\theta}-\theta _ {0}}{s(\widehat{\theta})}\right\vert \underset{d}{\longrightarrow}\vert Z+\delta\vert
$$

and thus the local power of a two-sided t test is

$$
    \lim _ {n \rightarrow \infty} ℙ\left[\text { Reject } ℍ _ {0}\right]=\lim _ {n \rightarrow \infty} ℙ[T\gt c]=ℙ[\vert Z+\delta\vert\gt c]=\Phi(\delta-c)+\Phi(-\delta-c)
$$

which is monotonically increasing in $\vert\delta\vert$.

**Note (printed slip).** The theorem states the local alternative as θₙ = r(βₙ) = r₀ + n^(−1/2) h; no r₀ is defined, so read θ₀, as in (9.17) and in the statistic T(θ₀).

**Note (addendum).** Mathematical completion (complete triangular-array derivation of `Theorem 9.10` and strict monotonicity of two-sided local power in $\vert\delta\vert$): (1) *Exact triangular-array conditions and proof*: Because $\beta _ {n}$ varies with $n$, single-distribution i.i.d. theorems (`Theorem 7.9`, `Theorem 7.10`) require triangular-array justification: let $\lbrace(Y _ {n,i}, X _ {n,i})\rbrace _ {i=1}^{n} \stackrel{\text{i.i.d.}}{\sim} ℙ _ {n}$ satisfy $Y _ {n,i} = X _ {n,i}^{\prime}\beta _ {n} + e _ {n,i}$ with $𝔼 _ {n}[X _ {n,i}e _ {n,i}] = 𝟎$, $\beta _ {n} = \beta _ {0} + n^{-1/2}d + o(n^{-1/2})$ solving $r(\beta _ {n}) = \theta _ {0} + n^{-1/2}h$ where $r \in C^{1}(U)$ on an open neighborhood $U$ of $\beta _ {0}$ ($r(\beta _ {0}) = \theta _ {0}$, $𝑹 := \nabla r(\beta _ {0}) \neq 𝟎$, so $h = 𝑹^{\prime}d$), uniform fourth-moment integrability $\lim _ {M \to \infty}\sup _ {n}𝔼 _ {n}[(\Vert X _ {n,i}\Vert^{4} + e _ {n,i}^{4})\mathbb{1}\lbrace\Vert X _ {n,i}\Vert + \vert e _ {n,i}\vert \gt M\rbrace] = 0$ (automatic in a constant-design shift model $Y _ {n,i} = X _ {i}^{\prime}\beta _ {n} + e _ {i}$ under `Assumption 7.2`), $𝑸 _ {XX,n} := 𝔼 _ {n}[X _ {n,i}X _ {n,i}^{\prime}] \to 𝑸 _ {XX} \gt 0$, and $\Omega _ {n} := 𝔼 _ {n}[X _ {n,i}X _ {n,i}^{\prime}e _ {n,i}^{2}] \to \Omega$ with $V _ {\theta} := 𝑹^{\prime}𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1}𝑹 \gt 0$. By Cauchy–Schwarz and the triangular-array WLLN and Lindeberg–Feller CLT (`Theorem 6.4`, `hansen_2022_probabilitystatistics :: Theorem 9.1`; the WLLN is `hansen_2022_probabilitystatistics :: Result (9.5 weak law under uniform integrability)` applied row-wise, with `hansen_2022_probabilitystatistics :: Theorem 9.6` for uniform integrability), $\widehat{𝑸} _ {XX,n} \xrightarrow{p} 𝑸 _ {XX}$ and $n^{-1/2}\sum _ {i=1}^{n}X _ {n,i}e _ {n,i} \xrightarrow{d} \mathrm{N}(𝟎, \Omega)$, whence $\sqrt{n}(\widehat{\beta} _ {n} - \beta _ {n}) \xrightarrow{d} Z _ {\beta} \sim \mathrm{N}(𝟎, 𝑽 _ {\beta})$ and $\widehat{𝑽} _ {\beta,n} \xrightarrow{p} 𝑽 _ {\beta}$. Differentiability of $r$ at $\beta _ {0}$ alone already gives $\sqrt{n}(\widehat{\theta} _ {n} - \theta _ {n}) = 𝑹^{\prime}\sqrt{n}(\widehat{\beta} _ {n} - \beta _ {n}) + o _ {p}(1)$ (expand $r(\widehat{\beta} _ {n})$ and $r(\beta _ {n})$ about $\beta _ {0}$, both within $O _ {p}(n^{-1/2})$ of it), while $\widehat{𝑹} _ {n} \xrightarrow{p} 𝑹$ uses $\nabla r$ near $\beta _ {0}$ and continuous at $\beta _ {0}$ (`Assumption 7.3`); alternatively, $r \in C^{1}(U)$ and the Mean Value Theorem on $U$ (w.p.a. 1 since $\widehat{\beta} _ {n} - \beta _ {0} = O _ {p}(n^{-1/2}) \xrightarrow{p} 0$) yield $\sqrt{n}(\widehat{\theta} _ {n} - \theta _ {n}) = \nabla r(\widetilde{\beta} _ {n})^{\prime}\sqrt{n}(\widehat{\beta} _ {n} - \beta _ {n})$ for $\widetilde{\beta} _ {n}$ between $\widehat{\beta} _ {n}$ and $\beta _ {n}$, so $\nabla r(\widetilde{\beta} _ {n}) \xrightarrow{p} 𝑹$ and $\widehat{𝑹} _ {n} = \nabla r(\widehat{\beta} _ {n}) \xrightarrow{p} 𝑹$ yield $\sqrt{n}(\widehat{\theta} _ {n} - \theta _ {n}) \xrightarrow{d} \sqrt{V _ {\theta}}Z$ ($Z \sim \mathrm{N}(0, 1){}$) and $\widehat{V} _ {\theta,n} \xrightarrow{p} V _ {\theta} \gt 0$. Slutsky's theorem (`Theorem 6.7`) gives $T(\theta _ {0}) = \frac{\sqrt{n}(\widehat{\theta} _ {n} - \theta _ {n}) + h}{\sqrt{\widehat{V} _ {\theta,n}}} \xrightarrow{d} Z + \delta$, and Portmanteau continuity at $\pm c$ gives $ℙ _ {n}[T(\theta _ {0}) \gt c] \to 1 - \Phi(c - \delta) = \Phi(\delta - c)$ and $ℙ _ {n}[\vert T(\theta _ {0})\vert \gt c] \to \Phi(\delta - c) + \Phi(-\delta - c)$. (2) *Proof of strict monotonicity in* $\vert\delta\vert$: For $\alpha \in (0, 1)$, $c = \Phi^{-1}(1 - \alpha/2) \gt 0$, and $g(\delta) := \Phi(\delta - c) + \Phi(-\delta - c)$ satisfies $g(-\delta) = g(\delta)$ and $g^{\prime}(\delta) = \phi(\delta - c) - \phi(\delta + c) = (2\pi)^{-1/2}e^{-(\delta^{2}+c^{2})/2}(e^{c\delta} - e^{-c\delta}) \gt 0$ for every ${\delta \gt 0}$ (since $c\delta \gt 0$), proving $g(\delta)$ is strictly increasing in $\vert\delta\vert$ with unique global minimum $g(0) = \alpha$.

**Note.** Section 9.22 derives the normal shift and calculates the one-sided probability while defining local power. The calculation directly above the theorem gives the two-sided probability. Section 9.22 Asymptotic Local Power. Source passage: Ch_09/Ch_09.md, lines 1017-1033; proof lines 937-977, 1003-1015; manuscript p. 249.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L3011-L3302). Also: [`theorem_9_10_two_sided_power_strictMono`](../../../lean/Hansen_METRICS/Ch09/PowerSimulationAndMultipleTesting.lean#L3304-L3364)
