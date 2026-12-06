[Econometrics: records](../README.md) / [`ch14`](../ch14.md) / part 1 of 9

### Definition (14.1 time series and frequency)

**Depends on:** none

**Statement.**
A **time series** $Y _ {t} \in ℝ^{m}$ is a process which is sequentially ordered over time. In this textbook we focus on discrete time series where $t$ is an integer, though there is also a considerable literature on continuous-time processes. To denote the time period it is typical to use the subscript $t$. The time series is **univariate** if $m=1$ and **multivariate** if $m\gt1$. This chapter is primarily focused on univariate time series models, though we describe the concepts for the multivariate case when the added generality does not add extra complication.

Most economic time series are recorded at discrete intervals such as annual, quarterly, monthly, weekly, or daily. The number of observaed periods $s$ per year is called the **frequency**. In most cases we will denote the observed sample by the periods $t=1, \ldots, n$.

Because of the sequential nature of time series we expect that observations close in calender time, e.g. $Y _ {t}$ and its **lagged** value $Y _ {t-1}$, will be dependent. This type of dependence structure requires a different distributional theory than for cross-sectional and clustered observations since we cannot divide the sample into independent groups. Many of the issues which distinguish time series from cross-section econometrics concern the modeling of these dependence relationships.

**Note (addendum).** Mathematical completion: In Lean 4 / `Mathlib` probability theory, an observed scalar or vector time series $(Y _ 1, \dots, Y _ n)$ is formalized as the finite-coordinate restriction $t \in \lbrace1, \dots, n\rbrace$ of a doubly-infinite measurable stochastic process $(Y _ t) _ {t \in ℤ}$ (or one-sided $(Y _ t) _ {t \in ℕ _ 0}$ when initial conditions at $t = 0$ are fixed) defined on a common underlying probability space $(\Omega, ℱ, ℙ)$ taking values in $(ℝ^m, ℬ(ℝ^m))$, where $t$ indexes equally spaced sampling intervals of fixed calendar length ${\Delta \tau \gt 0}$ (e.g., $\Delta \tau = 1/4$ year for quarterly data and $\Delta \tau = 1/12$ year for monthly data). Embedding finite samples into a doubly-infinite index set $ℤ$ is required so lag operators $Y _ {t-k}$ ($k \ge 1$) and shift-invariance definitions of stationarity (`Definition 14.1`, `Definition 14.2`) are well-defined for all $t$ without boundary truncation.

**Note.** Section 14.1 Introduction. Source passage: Ch_14/Ch_14.md, lines 7-11; manuscript p. 444.

---

### Definition (14.3 differences and growth rates)

**Depends on:** Definition (14.1 time series and frequency)

**Statement.**
The first difference of a series $Y _ {t}$ is

$$
    \Delta Y _ {t}=Y _ {t}-Y _ {t-1} .
$$

The second difference is

$$
    \Delta^{2} Y _ {t}=\Delta Y _ {t}-\Delta Y _ {t-1} .
$$

Higher-order differences can be defined similarly but are not used in practice. The annual, or year-on-year, change of a series $Y _ {t}$ with frequency $s$ is

$$
    \Delta _ {s} Y _ {t}=Y _ {t}-Y _ {t-s} .
$$

There are several methods to calculate growth rates. The one-period growth rate is the percentage change from period $t-1$ to period $t$ :

$$
    Q _ {t}=100\left(\frac{\Delta Y _ {t}}{Y _ {t-1}}\right)=100\left(\frac{Y _ {t}}{Y _ {t-1}}-1\right) . \qquad (14.1)
$$

The multiplication by 100 is not essential but scales $Q _ {t}$ so that it is a percentage. This is the transformation used for the plots in Figures 14.2(b)-(d). For quarterly data, $Q _ {t}$ is the quarterly growth rate. For monthly data, $Q _ {t}$ is the monthly growth rate.

For non-annual data the one-period growth rate (14.1) may be unappealing for interpretation. Consequently, statistical agencies commonly report "annualized" growth rates which is the annual growth which would occur if the one-period growth rate is compounded for a full year. For a series with frequency $s$ the annualized growth rate is

$$
    A _ {t}=100\left(\left(\frac{Y _ {t}}{Y _ {t-1}}\right)^{s}-1\right) . \qquad (14.2)
$$

Notice that $A _ {t}$ is a nonlinear function of $Q _ {t}$.

Year-on-year growth rates are

$$
    G _ {t}=100\left(\frac{\Delta _ {s} Y _ {t}}{Y _ {t-s}}\right)=100\left(\frac{Y _ {t}}{Y _ {t-s}}-1\right) .
$$

These do not need annualization.

Growth rates are closely related to logarithmic transformations. For small growth rates, $Q _ {t}, A _ {t}$ and $G _ {t}$ are approximately first differences in logarithms:

$$
    \begin{aligned}
    Q _ {t} & \simeq 100 \Delta \log Y _ {t} \cr
    A _ {t} & \simeq s \times 100 \Delta \log Y _ {t} \cr
    G _ {t} & \simeq 100 \Delta _ {s} \log Y _ {t} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Well-posedness of the logarithmic transformation $\log Y _ t$ and log difference $\Delta \log Y _ t = \log Y _ t - \log Y _ {t-1}$ in $ℝ$ requires strict positivity $Y _ t \gt 0$ $ℙ$-a.s. for all $t$ (hence macroeconomic series taking zero or negative values, such as net exports or real interest rates, cannot be log-differenced). For $Y _ t, Y _ {t-1} \gt 0$, write the exact one-period net simple return as $r _ t := (Y _ t - Y _ {t-1})/Y _ {t-1} \gt -1$, so $\Delta \log Y _ t = \log(1 + r _ t)$; by second-order Taylor expansion of $\log(1 + u)$ around $u = 0$, there exists $\xi _ t$ between ${0}$ and $r _ t$ such that $\log(1 + r _ t) - r _ t = -\frac{1}{2}\frac{r _ t^2}{(1 + \xi _ t)^2}$, yielding the explicit deterministic error bound $\vert\Delta \log Y _ t - r _ t\vert \le \frac{r _ t^2}{2\min(1, (1 + r _ t)^2)}$ (and in percentage units $\vert100\Delta \log Y _ t - 100 r _ t\vert \le \frac{50 r _ t^2}{\min(1, (1 + r _ t)^2)}$). Unlike simple percentage changes, log differences satisfy exact additive telescoping across $k \ge 1$ periods, $\Delta _ k \log Y _ t := \log Y _ t - \log Y _ {t-k} = \sum _ {j=0}^{k-1} \Delta \log Y _ {t-j}$ (hence exact annualization $400\Delta \log Y _ t$ vs four-quarter change $100(\log Y _ t - \log Y _ {t-4}) = \frac{1}{4}\sum _ {j=0}^3 400\Delta \log Y _ {t-j}$).

**Note.** Section 14.3 Differences and Growth Rates. Source passage: Ch_14/Ch_14.md, lines 35-85; manuscript p. 446-448.

---

### Definition 14.1

**Depends on:** Definition (14.1 time series and frequency)

**Statement.**
**Definition 14.1** $\left\lbrace Y _ {t}\right\rbrace$ is **covariance or weakly stationary** if the expectation $\mu=$ $𝔼\left[Y _ {t}\right]$ and covariance matrix $\Sigma=\mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right]=𝔼\left[\left(Y _ {t}-\mu\right)\left(Y _ {t}-\mu\right)^{\prime}\right]$ are finite and are independent of $t$, and the **autocovariances**

$$
    \Gamma(k)=\mathop{\mathrm{cov}}\nolimits\left(Y _ {t}, Y _ {t-k}\right)=𝔼\left[\left(Y _ {t}-\mu\right)\left(Y _ {t-k}-\mu\right)^{\prime}\right]
$$

are independent of $t$ for all $k$.

**Note (addendum).** Mathematical completion: On $(\Omega, ℱ, ℙ)$, well-posedness of covariance stationarity (weak stationarity) for $Y _ t \in ℝ^m$ requires finite second moments $𝔼\Vert Y _ t\Vert^2 \lt \infty$ for all $t \in ℤ$ (`MemLp Y_t 2 P`), which implies $𝔼\Vert Y _ t\Vert \le (𝔼\Vert Y _ t\Vert^2)^{1/2} \lt \infty$ so $\mu = 𝔼[Y _ t] \in ℝ^m$ is well-defined, and by the Cauchy-Schwarz inequality (`Result (Cauchy-Schwarz Inequality B.32)`) guarantees every cross-entry of $\Gamma(k) = 𝔼[(Y _ t - \mu)(Y _ {t-k} - \mu)'] \in ℝ^{m \times m}$ is automatically finite without an extra hypothesis: for any $u, v \in ℝ^m$, $\vert u'\Gamma(k)v\vert = \vert 𝔼[(u'(Y _ t - \mu))(v'(Y _ {t-k} - \mu))]\vert \le (u'\Gamma(0)u)^{1/2}(v'\Gamma(0)v)^{1/2}$ (giving $\vert\gamma(k)\vert \le \gamma(0)$ and $\gamma(-k) = \gamma(k)$ in the scalar case $m = 1$, and transpose symmetry $\Gamma(-k) = \Gamma(k)'$ since $\Gamma(-k) = 𝔼[(Y _ t - \mu)(Y _ {t+k} - \mu)'] = (𝔼[(Y _ {s} - \mu)(Y _ {s-k} - \mu)'])' = \Gamma(k)'$ with $s = t + k$). Furthermore, any covariance-stationary autocovariance sequence is necessarily Hermitian/block-Toeplitz positive semidefinite: for every $n \ge 1$ and $c _ 1, \dots, c _ n \in ℝ^m$, $\sum _ {i=1}^n \sum _ {j=1}^n c _ i'\Gamma(i - j)c _ j = 𝔼\big[\big(\sum _ {i=1}^n c _ i'(Y _ i - \mu)\big)^2\big] \ge 0$; conversely, by Brockwell and Davis (1991, Theorem 1.5.1) (for $m = 1$) and, for general $m$, the Gaussian construction (Kolmogorov extension of the consistent zero-mean normal finite-dimensional laws with covariances $\Gamma(i - j){}$), any sequence $\Gamma : ℤ \to ℝ^{m \times m}$ satisfying $\Gamma(-k) = \Gamma(k)'$ and this block-Toeplitz positive-semidefiniteness condition is the autocovariance function of a Gaussian strictly and covariance stationary process.

**Note.** In the univariate case the variance is written sigma^2 and the autocovariances gamma(k), with symmetry Gamma(-k) = Gamma(k)' and gamma(-k) = gamma(k). Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 97-103; manuscript p. 448.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

---

### Definition (14.4 autocorrelations)

**Depends on:** Definition 14.1

**Statement.**
The autocovariances summarize the linear dependence between $Y _ {t}$ and its lags. A scale-free measure of linear dependence in the univariate case are the **autocorrelations**

$$
    \rho(k)=\mathop{\mathrm{corr}}\nolimits\left(Y _ {t}, Y _ {t-k}\right)=\frac{\mathop{\mathrm{cov}}\nolimits\left(Y _ {t}, Y _ {t-k}\right)}{\sqrt{\mathop{\mathrm{var}}\nolimits\left[Y _ {t}\right] \mathop{\mathrm{var}}\nolimits\left[Y _ {t-1}\right]}}=\frac{\gamma(k)}{\sigma^{2}}=\frac{\gamma(k)}{\gamma(0)} .
$$

Notice by symmetry that $\rho(-k)=\rho(k)$.

**Note (printed slip).** The autocorrelation display prints $\mathop{\mathrm{var}}\nolimits[Y _ {t-1}]$ under the square root in $\mathop{\mathrm{corr}}\nolimits(Y _ {t}, Y _ {t-k})$; read $\mathop{\mathrm{var}}\nolimits[Y _ {t-k}]$ (both equal $\sigma^{2}$ under covariance stationarity).

**Note (addendum).** Mathematical completion: Well-posedness of $\rho(k) = \gamma(k)/\gamma(0)$ requires both covariance stationarity ($𝔼[Y _ t^2] \lt \infty$) and non-degeneracy $\gamma(0) = \sigma^2 = \mathop{\mathrm{var}}\nolimits[Y _ t] \gt 0$ (excluding constant processes $Y _ t = \mu$ $ℙ$-a.s., for which $\gamma(0) = 0$ leaves ${0}/0$ undefined). Under $0 \lt \gamma(0) \lt \infty$, `Definition 14.1` and Cauchy-Schwarz immediately yield $\rho(0) = 1$, evenness $\rho(-k) = \rho(k)$, $\vert\rho(k)\vert \le 1$ for all $k \in ℤ$ (with $\rho(k) = \pm 1$ iff $Y _ t - \mu = \pm(Y _ {t-k} - \mu)$ $ℙ$-a.s.), and positive semidefiniteness of every finite Toeplitz correlation matrix $[\rho(i - j)] _ {i,j=1}^n = \gamma(0)^{-1}[\gamma(i - j)] _ {i,j=1}^n \ge 0$ (Brockwell and Davis (1991, Proposition 1.5.1)).

**Note.** Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 111-117; manuscript p. 448.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

---

### Definition 14.2

**Depends on:** Definition (14.1 time series and frequency)

**Statement.**
**Definition 14.2** $\left\lbrace Y _ {t}\right\rbrace$ is **strictly stationary** if the joint distribution of $\left(Y _ {t}, \ldots, Y _ {t+\ell}\right)$ is independent of $t$ for all $\ell$.

**Note (addendum).** Mathematical completion: On $(\Omega, ℱ, ℙ)$, a process $(Y _ t) _ {t \in ℤ}$ taking values in $(ℝ^m, ℬ(ℝ^m))$ is strictly stationary iff for every $\ell \in ℕ _ 0$, every $t \in ℤ$, and every Borel set $B \in ℬ(ℝ^{m(\ell+1)})$, $ℙ((Y _ t, \dots, Y _ {t+\ell}) \in B) = ℙ((Y _ 0, \dots, Y _ \ell) \in B)$; by Monotone Class / $\pi\text{-}\lambda$ extension from finite cylinder sets (Bass (2024, Theorem 2.10), Davidson (1994, Section 13.2)), this is equivalent to shift-invariance $ℙ _ Y \circ T^{-1} = ℙ _ Y$ of the law $ℙ _ Y$ of $(Y _ t) _ {t \in ℤ}$ on the canonical sequence space $((ℝ^m)^{ℤ}, ℬ(ℝ^m)^{\otimes ℤ})$ under the left shift $(T y) _ t := y _ {t+1}$. Strict stationarity and covariance stationarity (`Definition 14.1`) neither imply each other without additional hypotheses: (i) if $Y _ t \stackrel{\text{i.i.d.}}{\sim} \mathrm{Cauchy}(0, 1)$, then $(Y _ t) _ {t \in ℤ}$ is strictly stationary (`Theorem 14.1`) yet fails covariance stationarity because $𝔼\vert Y _ t\vert = \infty$ and $𝔼[Y _ t^2] = \infty$ (whereas any strictly stationary process with $𝔼\Vert Y _ 0\Vert^2 \lt \infty$ IS covariance stationary, since $(Y _ t, Y _ {t-k}) \stackrel{d}{=} (Y _ k, Y _ 0)$ forces $𝔼[Y _ t] = 𝔼[Y _ 0]$ and $\mathop{\mathrm{cov}}\nolimits(Y _ t, Y _ {t-k}) = \mathop{\mathrm{cov}}\nolimits(Y _ k, Y _ 0){}$); (ii) conversely, if $(Y _ t) _ {t \in ℤ}$ are mutually independent with $Y _ {2k} \sim \mathrm{N}(0, 1)$ at even times and $Y _ {2k+1} \sim (\chi _ 1^2 - 1)/\sqrt{2}$ at odd times, then $𝔼[Y _ t] = 0$, $\mathop{\mathrm{var}}\nolimits[Y _ t] = 1$, and $\mathop{\mathrm{cov}}\nolimits(Y _ t, Y _ {t-k}) = 0$ for all $k \ne 0$, so $Y _ t$ is covariance stationary, yet $Y _ t$ is NOT strictly stationary because $𝔼[Y _ {2k}^3] = 0 \ne \sqrt{8} = 𝔼[Y _ {2k+1}^3]$.

**Note.** Under bounded variance a strictly stationary process is covariance stationary; throughout the chapter, unmodified 'stationary' refers to strict stationarity. Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 121-121; manuscript p. 448.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Theorem 14.1

**Depends on:** Definition 14.2

**Regime.** i.i.d. sequence Y_t; no moment condition

**Delivers.** strict stationarity of Y_t

**Statement.**
**Theorem 14.1** If $Y _ {t}$ is i.i.d., then it strictly stationary.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.1): Let $(e _ t) _ {t \in ℤ}$ be a sequence of mutually independent and identically distributed random vectors on $(\Omega, ℱ, ℙ)$ taking values in $(ℝ^m, ℬ(ℝ^m))$ with common marginal law $\nu(A) := ℙ(e _ 0 \in A)$ for $A \in ℬ(ℝ^m)$ (no moment assumptions are needed). Fix $\ell \in ℕ _ 0$ and $t \in ℤ$, and let $\mu _ {t,\ell}$ and $\mu _ {0,\ell}$ denote the joint probability laws of $(e _ t, \dots, e _ {t+\ell})$ and $(e _ 0, \dots, e _ \ell)$ on $((ℝ^m)^{\ell+1}, ℬ((ℝ^m)^{\ell+1})) = ((ℝ^m)^{\ell+1}, \bigotimes _ {j=0}^\ell ℬ(ℝ^m))$. For any measurable rectangle $R = A _ 0 \times \cdots \times A _ \ell$ with $A _ j \in ℬ(ℝ^m)$, mutual independence and identical marginal laws give $\mu _ {t,\ell}(R) = ℙ(\bigcap _ {j=0}^\ell \lbrace e _ {t+j} \in A _ j\rbrace) = \prod _ {j=0}^\ell ℙ(e _ {t+j} \in A _ j) = \prod _ {j=0}^\ell \nu(A _ j) = \mu _ {0,\ell}(R)$. Let $𝒜 _ 0$ be the collection of finite disjoint unions of such measurable rectangles; because $(A _ 0 \times \cdots \times A _ \ell) \cap (B _ 0 \times \cdots \times B _ \ell) = (A _ 0 \cap B _ 0) \times \cdots \times (A _ \ell \cap B _ \ell)$ and the complement of a rectangle is a finite disjoint union of rectangles, $𝒜 _ 0$ is a Boolean algebra generating $\bigotimes _ {j=0}^\ell ℬ(ℝ^m)$, and finite additivity gives $\mu _ {t,\ell}(E) = \mu _ {0,\ell}(E)$ for all $E \in 𝒜 _ 0$. Let $ℳ := \lbrace E \in \bigotimes _ {j=0}^\ell ℬ(ℝ^m) : \mu _ {t,\ell}(E) = \mu _ {0,\ell}(E)\rbrace$; by continuity of probability measures from below and above along monotone sequences, $ℳ$ is a monotone class containing $𝒜 _ 0$, so Halmos's Monotone Class Theorem (Bass (2024, Theorem 2.10)) yields $ℳ = \bigotimes _ {j=0}^\ell ℬ(ℝ^m)$, proving $(e _ t, \dots, e _ {t+\ell}) \stackrel{d}{=} (e _ 0, \dots, e _ \ell)$ and hence strict stationarity (`Definition 14.2`). Identical distribution cannot be dropped (strict stationarity forces equal marginals), nor can independence: if $e _ 0, e _ 1 \sim \mathrm{N}(0, 1)$ are independent and we set $e _ {2k} = e _ 0$, $e _ {2k+1} = e _ 1$ for $k \ge 1$ except $e _ 2 = e _ 1$, every $e _ t \sim \mathrm{N}(0, 1)$ is identically distributed yet $(e _ 0, e _ 1)$ has independent components while $(e _ 1, e _ 2) = (e _ 1, e _ 1)$ does not, violating strict stationarity.

**Note.** Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 131-131; manuscript p. 449.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Stationarity.lean#L71-L86)

---

### Theorem 14.2

**Depends on:** Definition 14.2

**Regime.** strictly stationary Y_t; measurable transformation X_t = phi(Y_t, Y\_{t-1}, Y\_{t-2}, ...) in R^q; no moment condition

**Delivers.** strict stationarity of transformed process X_t

**Statement.**
**Theorem 14.2** If $Y _ {t}$ is strictly stationary and $X _ {t}=\phi\left(Y _ {t}, Y _ {t-1}, Y _ {t-2}, \ldots\right) \in ℝ^{q}$ is a random vector then $X _ {t}$ is strictly stationary.

**Proof.**
Define $\widetilde{Y} _ {t}=\left(Y _ {t}, Y _ {t-1}, Y _ {t-2}, \ldots\right) \in ℝ^{m \times \infty}$ as the history of $Y _ {t}$ up to time $t$. Write $X _ {t}=\phi\left(\widetilde{Y} _ {t}\right)$. Let $B$ be the pre-image of $\left\lbrace X _ {t} \leq x\right\rbrace$ (the vectors $\widetilde{Y} \in ℝ^{m \times \infty}$ such that $\phi(\widetilde{Y}) \leq x$ ). Then

$$
    ℙ\left[X _ {t} \leq x\right]=ℙ\left[\phi\left(\widetilde{Y} _ {t}\right) \leq x\right]=ℙ\left[\widetilde{Y} _ {t} \in B\right] .
$$

Since $Y _ {t}$ is strictly stationary, $ℙ\left[\widetilde{Y} _ {t} \in B\right]$ is independent ${ }^{9}$ of $t$. This means that the distribution of $X _ {t}$ is independent of $t$. This argument can be extended to show that the distribution of $\left(X _ {t}, \ldots, X _ {t+\ell}\right)$ is independent of $t$. This means that $X _ {t}$ is strictly stationary as claimed.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.2): To formalize Footnote 9 cleanly in Lean 4 / `Mathlib` without assuming a finite lag cutoff, view $(Y _ t, Y _ {t-1}, \dots)$ as a measurable map $\Psi _ t : \Omega \to S$ into the countable product space $S := (ℝ^m)^{ℕ _ 0}$ equipped with the product Borel $\sigma$-algebra $𝒮 := \bigotimes _ {k=0}^\infty ℬ(ℝ^m)$, defined coordinatewise by $(\Psi _ t(\omega)) _ k := Y _ {t-k}(\omega)$, and assume $\phi : (S, 𝒮) \to (ℝ^q, ℬ(ℝ^q))$ is Borel measurable. Fix $t \in ℤ$ and $\ell \in ℕ _ 0$, and define the joint window map $\Xi _ {t,\ell} : \Omega \to (ℝ^m)^{ℕ _ 0}$ by $(\Xi _ {t,\ell}(\omega)) _ r := Y _ {t+\ell-r}(\omega)$ ($r \in ℕ _ 0$). For any cylinder rectangle $C = A _ 0 \times \cdots \times A _ N \times \prod _ {r \gt N} ℝ^m \in 𝒮$ ($A _ r \in ℬ(ℝ^m){}$), strict stationarity of $Y$ (`Definition 14.2`) gives $ℙ(\Xi _ {t,\ell} \in C) = ℙ((Y _ {t+\ell-N}, \dots, Y _ {t+\ell}) \in A _ N \times \cdots \times A _ 0) = ℙ((Y _ {\ell-N}, \dots, Y _ \ell) \in A _ N \times \cdots \times A _ 0) = ℙ(\Xi _ {0,\ell} \in C)$; since finite disjoint unions of such cylinder rectangles form an algebra generating $𝒮$, Halmos's Monotone Class Theorem (Bass (2024, Theorem 2.10)) implies equality of pushforward laws $ℙ \circ \Xi _ {t,\ell}^{-1} = ℙ \circ \Xi _ {0,\ell}^{-1}$ on all of $(S, 𝒮)$. Now define the deterministic map $H _ \ell : S \to (ℝ^q)^{\ell+1}$ by $H _ \ell(u _ 0, u _ 1, \dots) := (\phi(u _ \ell, u _ {\ell+1}, \dots), \phi(u _ {\ell-1}, u _ \ell, \dots), \dots, \phi(u _ 0, u _ 1, \dots))$, which is $(𝒮, ℬ((ℝ^q)^{\ell+1}))$-measurable because each shift $u \mapsto (u _ j, u _ {j+1}, \dots)$ has measurable coordinate projections. Observing that $(X _ t, X _ {t+1}, \dots, X _ {t+\ell}) = H _ \ell \circ \Xi _ {t,\ell}$ for all $t \in ℤ$, measurable pushforward invariance gives $ℙ((X _ t, \dots, X _ {t+\ell}) \in B) = ℙ(\Xi _ {t,\ell} \in H _ \ell^{-1}(B)) = ℙ(\Xi _ {0,\ell} \in H _ \ell^{-1}(B)) = ℙ((X _ 0, \dots, X _ \ell) \in B)$ for all $B \in ℬ((ℝ^q)^{\ell+1})$, proving strict stationarity of $(X _ t) _ {t \in ℤ}$.

**Note.** Section 14.5 Transformations of Stationary Processes. Source passage: Ch_14/Ch_14.md, lines 162-162; proof lines 2186-2192; manuscript p. 450.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Stationarity.lean#L162-L169)

---

### Definition (14.6 infinite-order moving average transformation)

**Depends on:** none

**Statement.**
A transformation which includes the full past history is an infinite-order moving average. For scalar $Y$ and coefficients $a _ {j}$ define the vector process

$$
    X _ {t}=\sum _ {j=0}^{\infty} a _ {j} Y _ {t-j} . \qquad (14.3)
$$

Many time-series models involve representations and transformations of the form (14.3).

**Note (addendum).** Mathematical completion: For scalar or vector sequences, the infinite series $X _ t = \sum _ {j=0}^\infty a _ j Y _ {t-j}$ denotes the limit as $N \to \infty$ of the finite-lag partial sums $S _ {t,N} := \sum _ {j=0}^N a _ j Y _ {t-j}$. In formal probability theory one must specify the topology of convergence: under `Theorem 14.3` ($𝔼\vert Y _ t\vert \lt \infty$ and $\sum _ {j=0}^\infty \vert a _ j\vert \lt \infty$), $S _ {t,N}$ converges both absolutely $ℙ$-a.s. and in $L^1(\Omega, ℱ, ℙ)$ (Brockwell and Davis (1991, Proposition 3.1.1)), whereas under weak white noise $Y _ t = e _ t$ with only square-summable weights $\sum _ {j=0}^\infty a _ j^2 \lt \infty$ (`Definition (14.21 infinite-order moving average process)`, `Theorem 14.18`), $S _ {t,N}$ converges in $L^2(\Omega, ℱ, ℙ)$ (`MemLp`) without necessarily converging $ℙ$-a.s. unless $(e _ t)$ is independent (Kolmogorov's Two-Series Theorem) or orthogonal with $\sum _ j a _ j^2 (\log j)^2 \lt \infty$.

**Note.** Section 14.6 Convergent Series. Source passage: Ch_14/Ch_14.md, lines 170-176; manuscript p. 450.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

---

### Definition 14.3

**Depends on:** Definition (14.6 infinite-order moving average transformation)

**Statement.**
**Definition 14.3** The infinite series (14.3) **converges almost surely** if $\sum _ {j=0}^{N} a _ {j} Y _ {t-j}$ has a finite limit as $N \rightarrow \infty$ with probability one. In this case we describe $X _ {t}$ as **convergent**.

**Referenced equations:**

$$
    X _ {t}=\sum _ {j=0}^{\infty} a _ {j} Y _ {t-j} . \qquad (14.3)
$$

**Note (addendum).** Mathematical completion: By completeness of $ℝ$ (`hansen_2022_probabilitystatistics :: Theorem A.2`), the sequence of partial sums $S _ N = \sum _ {j=0}^N b _ j$ converges to a finite real limit $S \in ℝ$ if and only if $(S _ N) _ {N \ge 0}$ is Cauchy: $\forall \epsilon \gt 0,\thinspace \exists M \in ℕ _ 0$ such that $\forall N \gt m \ge M$, $\vert S _ N - S _ m\vert = \vert\sum _ {j=m+1}^N b _ j\vert \lt \epsilon$. Absolute summability $\sum _ {j=0}^\infty \vert b _ j\vert \lt \infty$ implies convergence of $S _ N$ because $\vert\sum _ {j=m+1}^N b _ j\vert \le \sum _ {j=m+1}^N \vert b _ j\vert \to 0$ as $m, N \to \infty$ (`hansen_2022_probabilitystatistics :: Theorem A.3`), and also guarantees invariance of the sum under arbitrary index rearrangements.

**Note.** Section 14.6 Convergent Series. Source passage: Ch_14/Ch_14.md, lines 180-180; manuscript p. 450.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Theorem 14.3

**Depends on:** Definition 14.2, Definition 14.3, Definition (14.6 infinite-order moving average transformation), Theorem 14.2, hansen_2022_probabilitystatistics :: Theorem A.2, Result (Markov's Inequality (standard form) B.36), Result (Triangle Inequality B.1)

**Regime.** strictly stationary scalar Y_t with E&#124;Y&#124; < infty; absolutely summable coefficients sum\_{j=0}^infty &#124;a_j&#124; < infty

**Delivers.** almost sure convergence and strict stationarity of X_t = sum\_{j=0}^infty a_j Y\_{t-j}

**Statement.**
**Theorem 14.3** If $Y _ {t}$ is strictly stationary, $𝔼\vert Y\vert\lt\infty$, and $\sum _ {j=0}^{\infty}\left\vert a _ {j}\right\vert\lt\infty$, then (14.3) converges almost surely. Furthermore, $X _ {t}$ is strictly stationary.

**Referenced equations:**

$$
    X _ {t}=\sum _ {j=0}^{\infty} a _ {j} Y _ {t-j} . \qquad (14.3)
$$

$$
    ℙ[g(X)\gt\epsilon] \leq \epsilon^{-1} 𝔼[g(X)] . \qquad (\text{B.36})
$$

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert . \qquad (\text{B.1})
$$

**Proof.**
By the Cauchy criterion for convergence (see Theorem A.2 of *Probability and Statistics for Economists*), $S _ {N}=\sum _ {j=0}^{N} a _ {j} Y _ {t-j}$ converges almost surely if for all ${\epsilon\gt0}$,

$$
    \inf _ {N} \sup _ {j\gt N}\left\vert S _ {N+j}-S _ {N}\right\vert \leq \epsilon .
$$

Let $A _ {\epsilon}$ be this event. Its complement is

$$
    A _ {\epsilon}^{c}=\bigcap _ {N=1}^{\infty}\left\lbrace\sup _ {j\gt N}\left\vert\sum _ {i=N+1}^{N+j} a _ {i} Y _ {t-i}\right\vert\gt\epsilon\right\rbrace .
$$

This has probability

$$
    ℙ\left[A _ {\epsilon}^{c}\right] \leq \lim _ {N \rightarrow \infty} ℙ\left[\sup _ {j\gt N}\left\vert\sum _ {i=N+1}^{N+j} a _ {i} Y _ {t-i}\right\vert\gt\epsilon\right] \leq \lim _ {N \rightarrow \infty} \frac{1}{\epsilon} 𝔼\left[\sup _ {j\gt N}\left\vert\sum _ {i=N+1}^{N+j} a _ {i} Y _ {t-i}\right\vert\right] \leq \frac{1}{\epsilon} \lim _ {N \rightarrow \infty} \sum _ {i=N+1}^{\infty}\left\vert a _ {i}\right\vert 𝔼\left\vert Y _ {t-i}\right\vert=0 .
$$

The second equality is Markov's inequality (B.36) and the following is the triangle inequality (B.1). The limit is zero because $\sum _ {i=0}^{\infty}\left\vert a _ {i}\right\vert\lt\infty$ and $𝔼\left\vert Y _ {t}\right\vert\lt\infty$. Hence for all $\epsilon\gt0, ℙ\left[A _ {\epsilon}^{c}\right]=0$ and $ℙ\left[A _ {\epsilon}\right]=1$. This means that $S _ {N}$ converges with probability one, as claimed.

Since $Y _ {t}$ is strictly stationary then $X _ {t}$ is as well by Theorem 14.2.

**Note (addendum).** Mathematical completion: Two clarifications tighten the printed proof into a complete Lean-4 argument (see also Brockwell and Davis (1991, Proposition 3.1.1)). First, in the printed Cauchy-criterion calculation on p. 499, the difference between partial sums at $N$ and $N + m$ ($m \ge 1$) is $S _ {t,N+m} - S _ {t,N} = \sum _ {j=N+1}^{N+m} a _ j Y _ {t-j}$. By Tonelli's theorem for nonnegative measurable series and strict stationarity ($𝔼\vert Y _ {t-j}\vert = 𝔼\vert Y _ 0\vert =: C \lt \infty$), $𝔼\big[\sum _ {j=0}^\infty \vert a _ j\vert\vert Y _ {t-j}\vert\big] = \sum _ {j=0}^\infty \vert a _ j\vert 𝔼\vert Y _ {t-j}\vert = C\sum _ {j=0}^\infty \vert a _ j\vert \lt \infty$. Hence for each $t \in ℤ$, the event $\Omega _ t := \lbrace\omega \in \Omega : \sum _ {j=0}^\infty \vert a _ j\vert\vert Y _ {t-j}(\omega)\vert \lt \infty\rbrace$ has $ℙ(\Omega _ t) = 1$, and on $\Omega _ t$ the partial sums $S _ {t,N}(\omega)$ converge absolutely in $ℝ$ (`Definition 14.3`) to a limit $X _ t(\omega)$ while also converging in $L^1(\Omega, ℱ, ℙ)$ since $𝔼\vert X _ t - S _ {t,N}\vert \le C\sum _ {j=N+1}^\infty \vert a _ j\vert \to 0$. Second, to apply `Theorem 14.2` across all $t \in ℤ$ simultaneously with a *single* deterministic Borel-measurable function $\phi : ℝ^{ℕ _ 0} \to ℝ$, set $D := \lbrace u = (u _ 0, u _ 1, \dots) \in ℝ^{ℕ _ 0} : \sum _ {j=0}^\infty \vert a _ j\vert\vert u _ j\vert \lt \infty\rbrace \in ℬ(ℝ)^{\otimes ℕ _ 0}$ and define $\phi(u) := \lim _ {N \to \infty} \sum _ {j=0}^N a _ j u _ j$ for $u \in D$ and $\phi(u) := 0$ for $u \notin D$; $\phi$ is Borel measurable as the pointwise limit of measurable functions $\mathbb{1} _ D(u)\sum _ {j=0}^N a _ j u _ j$, and on the countable intersection $\Omega^\ast := \bigcap _ {t \in ℤ} \Omega _ t$ (which satisfies $ℙ(\Omega^\ast) = 1$ by countable subadditivity), $X _ t(\omega) = \phi(Y _ t(\omega), Y _ {t-1}(\omega), \dots)$ holds for all $t \in ℤ$, so `Theorem 14.2` yields strict stationarity of $(X _ t) _ {t \in ℤ}$. Both hypotheses are sharp: if $Y _ t \ge 0$ are i.i.d. with $ℙ(Y _ 0 \gt y) = (\log(e + y))^{-1}$ ($𝔼\vert Y _ 0\vert = \infty$) and $a _ j = (j + 1)^{-2}$ ($\sum _ {j=0}^\infty \vert a _ j\vert = \pi^2/6 \lt \infty$), then $\sum _ {j=1}^\infty ℙ(a _ j Y _ {t-j} \gt 1) \ge \sum _ {j=2}^\infty (3\log(j + 1))^{-1} = \infty$, so $\sum _ {j=0}^\infty a _ j Y _ {t-j}$ diverges $ℙ$-a.s. by the second Borel-Cantelli lemma; conversely, if $Y _ t$ are i.i.d. Rademacher (${\pm 1}$, $𝔼\vert Y _ 0\vert = 1 \lt \infty$) and $a _ j \equiv 1$, then $\sum _ {j=0}^\infty \vert a _ j\vert = \infty$ and $S _ {t,N}$ diverges everywhere.

**Note.** Section 14.6 Convergent Series. Source passage: Ch_14/Ch_14.md, lines 182-182; proof lines 2194-2214; manuscript p. 450.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Stationarity.lean#L180-L196)

---

### Definition (14.7 ergodicity)

**Depends on:** none

**Statement.**
A time series $Y _ {t}$ is **ergodic** if all invariant events are trivial, meaning that any event which is unaffected by time-shifts has probability either zero or one. This definition is rather abstract and difficult to grasp but fortunately it is not needed by most economists.

**Note (addendum).** Mathematical completion: Equation (14.5), $\lim _ {n \to \infty} \frac{1}{n}\sum _ {k=1}^n \vert\mathop{\mathrm{cov}}\nolimits(Y _ t, Y _ {t-k})\vert = 0$, requires finite second moments $𝔼[Y _ t^2] \lt \infty$ (`Definition 14.1`) to be well-posed and is properly termed *Cesàro autocovariance decay* (a sufficient condition for *mean-square ergodicity* $\mathop{\mathrm{var}}\nolimits[\bar{Y} _ n] \to 0$, as proved in `Result (14.8 variance of sample mean under stationarity)`), whereas true measure-theoretic *ergodicity* (`Definition (14.7 time-shift invariant and trivial events)`) requires NO second moments and instead demands that every shift-invariant event in $\sigma(Y _ t : t \in ℤ)$ have probability ${0}$ or ${1}$—equivalently, by `Theorem 14.7` and `Theorem 14.8`, that Cesàro covariance vanishing hold across *all* bounded Borel cylinder transformations $g(Y _ t, \dots, Y _ {t-\ell})$, not merely the linear identity $g(y) = y$. In particular, (14.5) alone does NOT imply measure-theoretic ergodicity: let $Z \sim \mathrm{U}[1, 2]$ be independent of $\varepsilon _ t \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$ and set $Y _ t := Z\varepsilon _ t$; then $Y _ t$ is strictly and covariance stationary with $\mathop{\mathrm{cov}}\nolimits(Y _ t, Y _ {t-k}) = 0$ for all $k \ge 1$, so (14.5) holds identically (${0} = 0$), yet $(Y _ t) _ {t \in ℤ}$ is NOT ergodic because $\frac{1}{n}\sum _ {t=1}^n Y _ t^2 \overset{\text{a.s.}\rule[-0.5ex]{0pt}{0pt}}{\longrightarrow} Z^2$, a non-degenerate random variable!

**Note.** Section 14.7 Ergodicity. Source passage: Ch_14/Ch_14.md, lines 192-192; manuscript p. 451.

---

### Theorem 14.4

**Depends on:** Definition 14.2, Definition (14.7 ergodicity), Theorem 14.14

**Regime.** i.i.d. sequence Y_t in R^m; no moment condition

**Delivers.** strict stationarity and ergodicity of Y_t

**Statement.**
**Theorem 14.4** If $Y _ {t} \in ℝ^{m}$ is i.i.d. then it strictly stationary and ergodic.

**Proof.**
See Theorem 14.14.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.4): Because the source defers `Theorem 14.4` to `Theorem 14.14` (which is also unproved in source), we supply a direct self-contained Kolmogorov / Carathéodory proof on the canonical sequence space that requires no moment assumptions (Davidson (1994, Theorem 13.17)). Let $(e _ t) _ {t \in ℤ}$ be i.i.d. in $(ℝ^m, ℬ(ℝ^m))$ with shift-invariant canonical law $ℙ _ e$ on $(\Omega _ 0, 𝒢) := ((ℝ^m)^{ℤ}, ℬ(ℝ^m)^{\otimes ℤ})$ under the left shift $(T u) _ t = u _ {t+1}$ (`Theorem 14.1`), and let $A \in 𝒢$ be any shift-invariant event ($T^{-1}(A) = A$, hence $T^{-k}(A) = A$ for all $k \in ℤ$). Let $𝒜 _ 0 \subseteq 𝒢$ be the Boolean algebra of finite-coordinate events depending on finitely many coordinates $\lbrace u _ j : \vert j\vert \le N\rbrace$ ($N \in ℕ _ 0$). Since $𝒢 = \sigma(𝒜 _ 0)$, for any ${\epsilon \gt 0}$ standard measure approximation (by showing $\lbrace E \in 𝒢 : \forall \epsilon \gt 0,\thinspace \exists B \in 𝒜 _ 0,\thinspace ℙ _ e(E \triangle B) \lt \epsilon\rbrace$ is a $\sigma$-algebra containing $𝒜 _ 0$) yields $N \in ℕ _ 0$ and $B \in \sigma(u _ j : \vert j\vert \le N)$ such that $ℙ _ e(A \triangle B) \lt \epsilon$. Set $k := 2N + 1$; then $T^{-k}(B) \in \sigma(u _ j : N + 1 \le j \le 3N + 1)$, whose coordinate index set is disjoint from $\lbrace-N, \dots, N\rbrace$. Because $(e _ t) _ {t \in ℤ}$ are mutually independent, the $\sigma$-algebras $\sigma(u _ j : \vert j\vert \le N)$ and $\sigma(u _ j : N + 1 \le j \le 3N + 1)$ are independent (by Monotone Class / $\pi\text{-}\lambda$ extension from rectangles, Bass (2024, Theorem 2.10)), so $ℙ _ e(B \cap T^{-k}(B)) = ℙ _ e(B)ℙ _ e(T^{-k}(B)) = ℙ _ e(B)^2$ by stationarity. Using $A = A \cap T^{-k}(A)$ and $(A \cap T^{-k}(A)) \triangle (B \cap T^{-k}(B)) \subseteq (A \triangle B) \cup T^{-k}(A \triangle B)$, stationarity gives $\vert ℙ _ e(A) - ℙ _ e(B)^2\vert \le ℙ _ e(A \triangle B) + ℙ _ e(T^{-k}(A \triangle B)) \lt 2\epsilon$, while $\vert ℙ _ e(A) - ℙ _ e(B)\vert \le ℙ _ e(A \triangle B) \lt \epsilon$. Letting ${\epsilon \downarrow 0}$ yields $ℙ _ e(A) = ℙ _ e(A)^2$, whence $ℙ _ e(A) \in \lbrace0, 1\rbrace$, establishing ergodicity (`Definition (14.7 time-shift invariant and trivial events)`).

**Note.** Section 14.7 Ergodicity. Source passage: Ch_14/Ch_14.md, lines 200-200; proof lines 2216-2216; manuscript p. 451.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Ergodicity.lean#L159-L224)

---

### Theorem 14.5

**Depends on:** Definition 14.2, Definition (14.7 ergodicity), Definition (14.7 time-shift invariant and trivial events), Theorem 14.2

**Regime.** strictly stationary and ergodic Y_t in R^m; transformation X_t = phi(Y_t, Y\_{t-1}, Y\_{t-2}, ...); no moment condition

**Delivers.** strict stationarity and ergodicity of transformed process X_t

**Statement.**
**Theorem 14.5** If $Y _ {t} \in ℝ^{m}$ is strictly stationary and ergodic and $X _ {t}=$ $\phi\left(Y _ {t}, Y _ {t-1}, Y _ {t-2}, \ldots\right)$ is a random vector, then $X _ {t}$ is strictly stationary and ergodic.

**Proof.**
Strict stationarity follows from Theorem 14.2. Let $\widetilde{Y} _ {t}$ and $\widetilde{X} _ {t}$ be the histories of $Y _ {t}$ and $X _ {t}$. Write $X _ {t}=\phi\left(\widetilde{Y} _ {t}\right)$. Let $A$ be an invariant event for $X _ {t}$. We want to show $ℙ[A]=0$ or 1 . The event $A$ is a collection of $\widetilde{X} _ {t}$ histories, and occurs if and and only if an associated collection of $\widetilde{Y} _ {t}$ histories occur. That is, for some sets $G$ and $H$,

$$
    A=\left\lbrace\widetilde{X} _ {t} \in G\right\rbrace=\left\lbrace\phi\left(\widetilde{Y} _ {t}\right) \in G\right\rbrace=\left\lbrace\widetilde{Y} _ {t} \in H\right\rbrace .
$$

The assumption that $A$ is invariant means it is unaffected by the time shift, thus can be written as

$$
    A=\left\lbrace\widetilde{X} _ {t+\ell} \in G\right\rbrace=\left\lbrace\widetilde{Y} _ {t+\ell} \in H\right\rbrace .
$$

This means the event $\left\lbrace\widetilde{Y} _ {t+\ell} \in H\right\rbrace$ is invariant. Since $Y _ {t}$ is ergodic the event has probability 0 or 1. Hence $ℙ[A]=0$ or 1, as desired.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.5): Strict stationarity of $(X _ t) _ {t \in ℤ}$ holds by `Theorem 14.2`. To make the shift-invariance step $H = \Phi^{-1}(G)$ on p. 499 completely explicit in Lean 4 (Walters (1982, Theorem 1.5)), let $(\Omega _ Y, 𝒢 _ Y) := ((ℝ^m)^{ℤ}, ℬ(ℝ^m)^{\otimes ℤ})$ and $(\Omega _ X, 𝒢 _ X) := ((ℝ^q)^{ℤ}, ℬ(ℝ^q)^{\otimes ℤ})$ with left-shift operators $(T _ Y y) _ t := y _ {t+1}$ and $(T _ X x) _ t := x _ {t+1}$. Given Borel-measurable $\phi : (ℝ^m)^{ℕ _ 0} \to ℝ^q$, define the sequence-level lift $\Phi : \Omega _ Y \to \Omega _ X$ coordinatewise by $(\Phi(y)) _ t := \phi(y _ t, y _ {t-1}, y _ {t-2}, \dots)$ for each $t \in ℤ$. Since every coordinate projection $\pi _ t \circ \Phi$ is a composition of $\phi$ with measurable coordinate maps on $\Omega _ Y$, $\Phi$ is $(𝒢 _ Y, 𝒢 _ X)$-measurable, and the canonical process path $X(\omega) = (X _ t(\omega)) _ {t \in ℤ}$ satisfies $X = \Phi \circ Y$, so $ℙ _ X = ℙ _ Y \circ \Phi^{-1}$. Crucially, $\Phi$ intertwines the shifts: for every $y \in \Omega _ Y$ and $t \in ℤ$, $(T _ X(\Phi(y))) _ t = (\Phi(y)) _ {t+1} = \phi(y _ {t+1}, y _ t, y _ {t-1}, \dots) = \phi((T _ Y y) _ t, (T _ Y y) _ {t-1}, \dots) = (\Phi(T _ Y y)) _ t$, i.e., $T _ X \circ \Phi = \Phi \circ T _ Y$. Now let $G \in 𝒢 _ X$ be any $T _ X$-invariant event ($T _ X^{-1}(G) = G$) and set $H := \Phi^{-1}(G) \in 𝒢 _ Y$; by the intertwining identity, $T _ Y^{-1}(H) = T _ Y^{-1}(\Phi^{-1}(G)) = (\Phi \circ T _ Y)^{-1}(G) = (T _ X \circ \Phi)^{-1}(G) = \Phi^{-1}(T _ X^{-1}(G)) = \Phi^{-1}(G) = H$, so $H$ is a $T _ Y$-invariant event in $𝒢 _ Y$. By ergodicity of $(Y _ t) _ {t \in ℤ}$, $ℙ _ X(G) = ℙ _ Y(\Phi^{-1}(G)) = ℙ _ Y(H) \in \lbrace0, 1\rbrace$, proving ergodicity of $(X _ t) _ {t \in ℤ}$.

**Note.** Section 14.7 Ergodicity. Source passage: Ch_14/Ch_14.md, lines 204-204; proof lines 2218-2230; manuscript p. 451.

**Note (references).** (1) Walters, Peter (1982): *An Introduction to Ergodic Theory*, Springer. · [DOI 10.1007/978-1-4612-5775-2](https://doi.org/10.1007/978-1-4612-5775-2) · [ISBN 0-387-90599-5](https://openlibrary.org/isbn/0387905995)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Stationarity.lean#L198-L205)

---

### Theorem 14.6

**Depends on:** Definition 14.2, Definition 14.3, Definition (14.6 infinite-order moving average transformation), Definition (14.7 ergodicity)

**Regime.** strictly stationary and ergodic Y_t with E&#124;Y&#124; < infty; absolutely summable coefficients sum\_{j=0}^infty &#124;a_j&#124; < infty

**Delivers.** strict stationarity and ergodicity of infinite-order moving average X_t = sum\_{j=0}^infty a_j Y\_{t-j}

**Statement.**
**Theorem 14.6** If $Y _ {t}$ is strictly stationary, ergodic, $𝔼\vert Y\vert\lt\infty$, and $\sum _ {j=0}^{\infty}\left\vert a _ {j}\right\vert\lt\infty$ then $X _ {t}=\sum _ {j=0}^{\infty} a _ {j} Y _ {t-j}$ is strictly stationary and ergodic.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.6): Assume $(Y _ t) _ {t \in ℤ}$ is a scalar strictly stationary and ergodic process with $𝔼\vert Y _ t\vert \lt \infty$ and $\sum _ {j=0}^\infty \vert a _ j\vert \lt \infty$ (the proof extends verbatim to $Y _ t \in ℝ^m$ and matrices $A _ j \in ℝ^{q \times m}$ with $\sum _ {j=0}^\infty \Vert A _ j\Vert \lt \infty$, as used in `Theorem 15.4`). As established in the completion of `Theorem 14.3` via Tonelli's theorem, for each $t \in ℤ$ the event $\Omega _ t := \lbrace\omega \in \Omega : \sum _ {j=0}^\infty \vert a _ j\vert\vert Y _ {t-j}(\omega)\vert \lt \infty\rbrace$ satisfies $ℙ(\Omega _ t) = 1$, so the countable intersection $\Omega^\ast := \bigcap _ {t \in ℤ} \Omega _ t$ also satisfies $ℙ(\Omega^\ast) = 1$, and $X _ t = \sum _ {j=0}^\infty a _ j Y _ {t-j}$ converges absolutely on $\Omega^\ast$ (and in $L^1(\Omega, ℱ, ℙ){}$). Define the deterministic Borel-measurable set $D := \lbrace u = (u _ 0, u _ 1, \dots) \in ℝ^{ℕ _ 0} : \sum _ {j=0}^\infty \vert a _ j\vert\vert u _ j\vert \lt \infty\rbrace \in ℬ(ℝ)^{\otimes ℕ _ 0}$ and Borel-measurable map $\phi : ℝ^{ℕ _ 0} \to ℝ$ by $\phi(u) := \sum _ {j=0}^\infty a _ j u _ j$ for $u \in D$ and $\phi(u) := 0$ for $u \notin D$. Setting $\widetilde{X} _ t := \phi(Y _ t, Y _ {t-1}, \dots)$ for all $t \in ℤ$, `Theorem 14.5` immediately implies that $(\widetilde{X} _ t) _ {t \in ℤ}$ is strictly stationary and ergodic; since $ℙ(\forall t \in ℤ,\thinspace X _ t = \widetilde{X} _ t) \ge ℙ(\Omega^\ast) = 1$, the sequence laws of $(X _ t) _ {t \in ℤ}$ and $(\widetilde{X} _ t) _ {t \in ℤ}$ on $(ℝ^{ℤ}, ℬ(ℝ)^{\otimes ℤ})$ are identical ($ℙ _ X = ℙ _ {\widetilde{X}}$), so $(X _ t) _ {t \in ℤ}$ is strictly stationary and ergodic.

**Note.** Presented immediately after Theorem 14.5 as an application of Theorems 14.3 and 14.5 to the convergent moving average transformation (14.3). Section 14.7 Ergodicity. Source passage: Ch_14/Ch_14.md, lines 208-208; manuscript p. 451.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Stationarity.lean#L207-L215)

---

### Theorem 14.7

**Depends on:** Definition 14.2, Definition (14.7 ergodicity), Theorem 14.8

**Regime.** strictly stationary and ergodic scalar Y_t in R with E[Y^2] < infty

**Delivers.** Cesaro mean of autocovariances n^{-1} sum\_{ell=1}^n cov(Y_t, Y\_{t+ell}) converges to 0

**Statement.**
**Theorem 14.7** If $Y _ {t} \in ℝ$ is strictly stationary, ergodic, and $𝔼\left[Y^{2}\right]\lt\infty$, then

$$
    \lim _ {n \rightarrow \infty} \frac{1}{n} \sum _ {\ell=1}^{n} \mathop{\mathrm{cov}}\nolimits\left(Y _ {t}, Y _ {t+\ell}\right)=0 . \qquad (14.4)
$$

**Proof.**
Suppose $Y _ {t}$ is discrete with support on $\left(\tau _ {1}, \ldots, \tau _ {N}\right)$ and without loss of generality assume $𝔼\left[Y _ {t}\right]=0$. Then by Theorem 14.8

$$
    \begin{aligned}
    \lim _ {n \rightarrow \infty} \frac{1}{n} \sum _ {\ell=1}^{n} \mathop{\mathrm{cov}}\nolimits\left(Y _ {t}, Y _ {t+\ell}\right) & =\lim _ {n \rightarrow \infty} \frac{1}{n} \sum _ {\ell=1}^{n} 𝔼\left[Y _ {t} Y _ {t+\ell}\right] \cr
    & =\lim _ {n \rightarrow \infty} \frac{1}{n} \sum _ {\ell=1}^{n} \sum _ {j=1}^{N} \sum _ {k=1}^{N} \tau _ {j} \tau _ {k} ℙ\left[Y _ {t}=\tau _ {j}, Y _ {t+\ell}=\tau _ {k}\right] \cr
    & =\sum _ {j=1}^{N} \sum _ {k=1}^{N} \tau _ {j} \tau _ {k} \lim _ {n \rightarrow \infty} \frac{1}{n} \sum _ {\ell=1}^{n} ℙ\left[Y _ {t}=\tau _ {j}, Y _ {t+\ell}=\tau _ {k}\right] \cr
    & =\sum _ {j=1}^{N} \sum _ {k=1}^{N} \tau _ {j} \tau _ {k} ℙ\left[y _ {t}=\tau _ {j}\right] ℙ\left[Y _ {t+\ell}=\tau _ {k}\right] \cr
    & =𝔼\left[Y _ {t}\right] 𝔼\left[Y _ {t+\ell}\right] \cr
    & =0 .
    \end{aligned}
$$

which is (14.4). This can be extended to the case of continuous distributions using the monotone convergence theorem. See Corollary 14.8 of Davidson (1994).

**Note (printed slip).** In the proof, the fourth line of the aligned display prints lowercase $y _ {t}$ in $ℙ[y _ {t}=\tau _ {j}]$; read $Y _ {t}$.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.7): Note first a citation numbering typo in the source: "Corollary 14.8 of Davidson (1994)" refers to Davidson (1994, Corollary 13.14) in Chapter 13 (similarly `Theorem 14.8` below corresponds to Davidson (1994, Theorem 13.13)). Second, to avoid applying the Monotone Convergence Theorem directly to signed/indefinite products where the monotonicity direction breaks down on mixed-sign terms, complete the approximation in $L^2(\Omega, ℱ, ℙ)$ as follows. Assume $(Y _ t) _ {t \in ℤ}$ is strictly stationary and ergodic in $ℝ^m$ and $g, h : (ℝ^m)^{\ell+1} \to ℝ$ are Borel measurable with $𝔼[g(Y _ 0, \dots, Y _ \ell)^2] \lt \infty$ and $𝔼[h(Y _ 0, \dots, Y _ \ell)^2] \lt \infty$. Set $U _ t := g(Y _ t, \dots, Y _ {t-\ell})$ and $V _ t := h(Y _ t, \dots, Y _ {t-\ell})$, which belong to $L^2(\Omega, \sigma(Y _ s : s \in ℤ), ℙ)$ with $\Vert U _ t\Vert _ {L^2} = \Vert U _ 0\Vert _ {L^2}$ and $\Vert V _ t\Vert _ {L^2} = \Vert V _ 0\Vert _ {L^2}$ by strict stationarity (`Theorem 14.2`). For any two simple functions $U^{(M)} = \sum _ {i=1}^{p} a _ i \mathbb{1} _ {A _ i}$ and $V^{(M)} = \sum _ {j=1}^{q} b _ j \mathbb{1} _ {B _ j}$ with $A _ i, B _ j \in \sigma(Y _ 0, \dots, Y _ {-\ell})$, denoting the Koopman shift operator on $L^2(\Omega, \sigma(Y _ s : s \in ℤ), ℙ)$ by $(S^k \mathbb{1} _ A)(\omega) := \mathbb{1} _ {T^{-k}(A)}(Y(\omega))$ (an $L^2$-isometry by strict stationarity), bilinearity and `Theorem 14.8` give $\frac{1}{n}\sum _ {k=1}^n 𝔼[U^{(M)} S^{-k} V^{(M)}] = \sum _ {i=1}^p \sum _ {j=1}^q a _ i b _ j \big(\frac{1}{n}\sum _ {k=1}^n ℙ(A _ i \cap T^{k}(B _ j))\big) \to \sum _ {i=1}^p \sum _ {j=1}^q a _ i b _ j ℙ(A _ i)ℙ(B _ j) = 𝔼[U^{(M)}]𝔼[V^{(M)}]$ (using $ℙ(T^{-k}(A _ i) \cap B _ j) = ℙ(A _ i \cap T^k(B _ j))$ by shift-invariance of $ℙ _ Y$). Given ${\epsilon \gt 0}$, since simple functions in $L^2(\Omega, \sigma(Y _ 0, \dots, Y _ {-\ell}), ℙ)$ are dense (Bass (2024, Exercise 15.2)), choose $U^{(M)}, V^{(M)}$ with $\Vert U _ 0 - U^{(M)}\Vert _ {L^2} \lt \epsilon$ and $\Vert V _ 0 - V^{(M)}\Vert _ {L^2} \lt \epsilon$. By Cauchy-Schwarz and the isometric property $\Vert S^{-k}W\Vert _ {L^2} = \Vert W\Vert _ {L^2}$, uniformly across all $k \ge 1$ we have $\vert 𝔼[U _ t V _ {t-k}] - 𝔼[U^{(M)} S^{-k} V^{(M)}]\vert \le \Vert U _ 0 - U^{(M)}\Vert _ {L^2}\Vert V _ 0\Vert _ {L^2} + \Vert U^{(M)}\Vert _ {L^2}\Vert V _ 0 - V^{(M)}\Vert _ {L^2} \le \epsilon(\Vert V _ 0\Vert _ {L^2} + \Vert U _ 0\Vert _ {L^2} + \epsilon)$, and the identical bound holds for $\vert 𝔼[U _ 0]𝔼[V _ 0] - 𝔼[U^{(M)}]𝔼[V^{(M)}]\vert$. Averaging over $k = 1, \dots, n$, taking $\limsup _ {n \to \infty}$, and letting ${\epsilon \downarrow 0}$ yields $\lim _ {n \to \infty} \frac{1}{n}\sum _ {k=1}^n 𝔼[U _ t V _ {t-k}] = 𝔼[U _ 0]𝔼[V _ 0]$.

**Note.** The proof in Section 14.47 establishes the finite-support discrete case via Theorem 14.8 and cites Corollary 14.8 of Davidson (1994) for extension to continuous distributions. Section 14.7 Ergodicity. Source passage: Ch_14/Ch_14.md, lines 212-216; proof lines 2232-2245; manuscript p. 451.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/ErgodicAverages.lean#L75-L141)

---

### Definition (14.7 time-shift invariant and trivial events)

**Depends on:** Definition (14.7 ergodicity)

**Statement.**
As we stated above, by definition the series $Y _ {t} \in ℝ^{m}$ is ergodic if all invariant events are trivial. To understand this we introduce some technical definitions. First, we can write an event as $A=\left\lbrace\widetilde{Y} _ {t} \in G\right\rbrace$ where $\widetilde{Y} _ {t}=\left(\ldots, Y _ {t-1}, Y _ {t}, Y _ {t+1}, \ldots\right)$ is an infinite history and $G \subset ℝ^{m \infty}$. Second, the $\ell^{th}$ **time-shift** of $\widetilde{Y} _ {t}$ is defined as $\widetilde{Y} _ {t+\ell}=\left(\ldots, Y _ {t-1+\ell}, Y _ {t+\ell}, Y _ {t+1+\ell}, \ldots\right)$. Thus $\widetilde{Y} _ {t+\ell}$ replaces each observation in $\widetilde{Y} _ {t}$ by its $\ell^{th}$ shifted value $Y _ {t+\ell}$. A time-shift of the event $A=\left\lbrace\widetilde{Y} _ {t} \in G\right\rbrace$ is $A _ {\ell}=\left\lbrace\widetilde{Y} _ {t+\ell} \in G\right\rbrace$. Third, an event $A$ is called **invariant** if it is unaffected by a time-shift, so that $A _ {\ell}=A$. Thus replacing any history $\widetilde{Y} _ {t}$ with its shifted history $\widetilde{Y} _ {t+\ell}$ doesn't change the event. Invariant events are rather special. An example of an invariant event is $A=\left\lbrace\max _ {-\infty\lt t\lt\infty} Y _ {t} \leq 0\right\rbrace$. Fourth, an event $A$ is called **trivial** if either $ℙ[A]=0$ or $ℙ[A]=1$. You can think of trivial events as essentially non-random. Recall, by definition $Y _ {t}$ is ergodic if all invariant events are trivial. This means that any event which is unaffected by a time shift is trivial - is essentially non-random. For example, again consider the invariant event $A=\left\lbrace\max _ {-\infty\lt t\lt\infty} Y _ {t} \leq 0\right\rbrace$. If $Y _ {t}=Z \sim \mathrm{\nobreakspace N}(0,1)$ for all $t$ then $ℙ[A]=ℙ[Z \leq 0]=0.5$. Since this does not equal 0 or 1 then $Y _ {t}=Z$ is not ergodic. However, if $Y _ {t}$ is i.i.d. $\mathrm{N}(0,1)$ then $ℙ\left[\max _ {-\infty\lt t\lt\infty} Y _ {t} \leq 0\right]=0$. This is a trivial event. For $Y _ {t}$ to be ergodic (it is in this case) all such invariant events must be trivial.

**Note (addendum).** Mathematical completion: Formally, let $\Omega _ Y := (ℝ^m)^{ℤ}$ equipped with the product Borel $\sigma$-algebra $𝒢 _ Y := ℬ(ℝ^m)^{\otimes ℤ}$, let $T : \Omega _ Y \to \Omega _ Y$ be the invertible measurable left-shift bijection $(T y) _ t := y _ {t+1}$, and let $ℙ _ Y(A) := ℙ((Y _ t) _ {t \in ℤ} \in A)$ for $A \in 𝒢 _ Y$ be the sequence law of $(Y _ t) _ {t \in ℤ}$. Strict stationarity (`Definition 14.2`) means $T$ is measure-preserving: $ℙ _ Y(T^{-1}(A)) = ℙ _ Y(A)$ for all $A \in 𝒢 _ Y$. The collection of strictly shift-invariant events $ℐ := \lbrace A \in 𝒢 _ Y : T^{-1}(A) = A\rbrace$ is a $\text{sub-}\sigma$-algebra of $𝒢 _ Y$, and $(Y _ t) _ {t \in ℤ}$ is *ergodic* iff $ℐ$ is $ℙ _ Y$-trivial ($\forall A \in ℐ,\thinspace ℙ _ Y(A) \in \lbrace0, 1\rbrace$); note that scoping $A$ to $𝒢 _ Y = \sigma(Y _ t : t \in ℤ)$ (rather than an enlarged ambient $ℱ$ carrying independent auxiliary coins) is essential, and requiring $ℙ _ Y(A) \in \lbrace0, 1\rbrace$ for strictly invariant sets $T^{-1}(A) = A$ is equivalent to requiring it for $ℙ _ Y$-almost-invariant sets satisfying $ℙ _ Y(A \triangle T^{-1}(A)) = 0$ (given $ℙ _ Y(A \triangle T^{-1}(A)) = 0$, $A^\ast := \limsup _ {n \to \infty} T^{-n}(A) \in ℐ$ satisfies $ℙ _ Y(A \triangle A^\ast) = 0$).

**Note.** Section 14.7 Ergodicity. Source passage: Ch_14/Ch_14.md, lines 222-222; manuscript p. 452.

---

### Theorem 14.8

**Depends on:** Definition 14.2, Definition (14.7 ergodicity), Definition (14.7 time-shift invariant and trivial events)

**Regime.** strictly stationary series Y_t in R^m; no moment condition

**Delivers.** equivalence between ergodicity and Cesaro asymptotic independence of shifted events (14.5)

**Statement.**
**Theorem 14.8** A stationary series $Y _ {t} \in ℝ^{m}$ is ergodic iff for all events $A$ and $B$

$$
    \lim _ {n \rightarrow \infty} \frac{1}{n} \sum _ {\ell=1}^{n} ℙ\left[A _ {\ell} \cap B\right]=ℙ[A] ℙ[B] . \qquad (14.5)
$$

**Proof.** Not proved in source. The book says: "See Walters (1982), Corollary 1.14.2, or Davidson (1994), Theorem 14.7."

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.8): First, note two precision points: (i) the events $A, B$ must belong to the canonical process $\sigma$-algebra $𝒢 _ Y = ℬ(ℝ^m)^{\otimes ℤ}$ (with $A _ k := T^{-k}(A)$, so $ℙ _ Y(A _ k \cap B) = ℙ _ Y(T^{-k}(A) \cap B)$ for a strictly stationary ergodic process $(Y _ t) _ {t \in ℤ}$); (ii) the source's citation "Theorem 14.7 of Davidson (1994)" refers to Davidson (1994, Theorem 13.13) (see also Walters (1982, Theorem 1.14) / von Neumann's Mean Ergodic Theorem, Reed and Simon (1980, Theorem II.11)). To keep the derivation chain `Theorem 14.8` $\Rightarrow$ `Theorem 14.7` $\Rightarrow$ `Theorem 14.9` completely non-circular (Davidson proves his Theorem 13.13 from Birkhoff's theorem, whereas Hansen proves `Theorem 14.9` from `Theorem 14.8`), we give the direct self-contained Hilbert-space proof of von Neumann's Mean Ergodic Theorem on $H := L^2(\Omega _ Y, 𝒢 _ Y, ℙ _ Y)$. Define the Koopman operator $(U f)(y) := f(T y)$ for $f \in H$; because $T$ is a measure-preserving bijection ($ℙ _ Y \circ T^{-1} = ℙ _ Y$), $U : H \to H$ is a unitary linear operator ($\Vert Uf\Vert _ 2 = \Vert f\Vert _ 2$, $U^\ast = U^{-1}$). Let $F := \lbrace f \in H : Uf = f\rbrace$ be the closed subspace of $U$-invariant functions, and let $R := \overline{\mathop{\mathrm{ran}}\nolimits}(I - U)$ be the $L^2$-closure of $\lbrace g - Ug : g \in H\rbrace$. If $h \in R^\perp$, then for every $g \in H$, $0 = \langle h, g - Ug \rangle = \langle h - U^\ast h, g \rangle$, so $U^\ast h = h$ and hence $Uh = UU^\ast h = h$, proving $R^\perp \subseteq F$; conversely, if $f \in F$, then $\langle f, g - Ug \rangle = \langle f - U^\ast f, g \rangle = 0$ for all $g \in H$, so $F = R^\perp$ and $H = F \oplus R$ as an orthogonal direct sum. Next, by ergodicity (`Definition (14.7 time-shift invariant and trivial events)`), any $f \in F$ has a representative with $\lbrace y : f(y) \gt c\rbrace$ $T$-invariant up to $ℙ _ Y$-null sets, hence of probability ${0}$ or ${1}$ for every $c \in ℚ$, forcing $f = 𝔼[f]$ $ℙ _ Y$-a.s.; thus $F = \mathop{\mathrm{span}}\nolimits\lbrace1\rbrace$ and the orthogonal projection onto $F$ is $P _ F f = 𝔼[f]$. Now for any $f = g - Ug \in \mathop{\mathrm{ran}}\nolimits(I - U)$, the Cesàro averages telescope: $\frac{1}{n}\sum _ {k=1}^n U^k(g - Ug) = \frac{1}{n}(Ug - U^{n+1}g)$, so $\Vert\frac{1}{n}\sum _ {k=1}^n U^k f\Vert _ 2 \le \frac{2\Vert g\Vert _ 2}{n} \to 0$ as $n \to \infty$. Since $\Vert\frac{1}{n}\sum _ {k=1}^n U^k\Vert _ {\mathrm{op}} \le 1$, density of $\mathop{\mathrm{ran}}\nolimits(I - U)$ in $R$ gives $\Vert\frac{1}{n}\sum _ {k=1}^n U^k r\Vert _ 2 \to 0$ for all $r \in R$. Decomposing $\mathbb{1} _ A = ℙ _ Y(A) + r _ A$ with $r _ A \in R$ gives $\big\Vert\frac{1}{n}\sum _ {k=1}^n \mathbb{1} _ {T^{-k}(A)} - ℙ _ Y(A)\big\Vert _ 2 = \big\Vert\frac{1}{n}\sum _ {k=1}^n U^k r _ A\big\Vert _ 2 \to 0$; taking the $L^2$ inner product with $\mathbb{1} _ B$ and applying Cauchy-Schwarz yields $\big\vert\frac{1}{n}\sum _ {k=1}^n ℙ _ Y(A _ k \cap B) - ℙ _ Y(A)ℙ _ Y(B)\big\vert \le \big\Vert\frac{1}{n}\sum _ {k=1}^n \mathbb{1} _ {T^{-k}(A)} - ℙ _ Y(A)\big\Vert _ 2 \Vert\mathbb{1} _ B\Vert _ 2 \to 0$. Conversely, if (14.5) holds for all $A, B$, take $A = B$ shift-invariant: then $A _ {\ell} \cap A = A$, so $ℙ _ Y(A) = ℙ _ Y(A)^{2} \in \lbrace0, 1\rbrace$ and $(Y _ t)$ is ergodic.

**Note.** Section 14.7 Ergodicity. Source passage: Ch_14/Ch_14.md, lines 226-230; manuscript p. 452.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Reed, Michael and Barry Simon (1980): *Methods of Modern Mathematical Physics I: Functional Analysis*, Revised and Enlarged Edition, Academic Press. · [ISBN 0-12-585050-6](https://openlibrary.org/isbn/0125850506) (3) Walters, Peter (1982): *An Introduction to Ergodic Theory*, Springer. · [DOI 10.1007/978-1-4612-5775-2](https://doi.org/10.1007/978-1-4612-5775-2) · [ISBN 0-387-90599-5](https://openlibrary.org/isbn/0387905995)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Ergodicity.lean#L104-L115)

---

[Next part](part_02.md)
