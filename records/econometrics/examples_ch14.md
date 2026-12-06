<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch14.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 26 entries (26 Example); 9 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (14.2 FRED-QD and FRED-MD macroeconomic series)

**Depends on:** Definition (14.1 time series and frequency)

**Statement.**
Many economic time series are macroeconomic variables. An excellent resource for U.S. macroeconomic data are the FRED-MD and FRED-QD databases which contain a wide set of monthly and quarterly variables, assembled and maintained by the St. Louis Federal Reserve Bank. See McCracken and Ng (2016, 2021). The datasets FRED-MD and FRED-QD for 1959-2017 are posted on the textbook website. FRED-MD has 129 variables over 708 months. FRED-QD has 248 variables over 236 quarters.

When working with time series data one of the first tasks is to plot the series against time. In Figures 14.1-14.2 we plot eight example time series from FRED-QD and FRED-MD. As is conventional, the x-axis displays calendar dates (in this case years) and the y-axis displays the level of the series. The series plotted are: (1a) Real U.S. GDP (*gdpc1*); (1b) U.S.-Canada exchange rate (*excausx*); (1c) Interest rate on U.S. 10-year Treasury bond (*gs10*); (1d) Real crude oil price (*oilpricex*); (2a) U.S. unemployment rate (*unrate*); (2b) U.S. real non-durables consumption growth rate (growth rate of *pcndx*); (2c) U.S. CPI inflation rate (growth rate of *cpiaucsl*); (2d) S\&P 500 return (growth rate of *sp500*). (1a) and (2b) are quarterly series, the rest are monthly.

*[Figure 14.1: image not reproduced; see manuscript p. 445.]*
Figure 14.1: GDP, Exchange Rate, Interest Rate, Oil Price

Many of the plots are smooth, meaning that the neighboring values (in calendar time) are similar to one another and hence are serially correlated. Some of the plots are non-smooth, meaning that the neighboring values are less similar and hence less correlated. At least one plot (real GDP) displays an upward trend.

*[Figure 14.2: image not reproduced; see manuscript p. 446.]*
Figure 14.2: Unemployment Rate, Consumption Growth Rate, Inflation Rate, and S\&P 500 Return

**Note.** Section 14.2 Examples. Source passage: Ch_14/Ch_14.md, lines 17-27; manuscript p. 444-446.

**Note (references).** (1) McCracken, Michael W. and Serena Ng (2016): “FRED-MD: A Monthly Database for Macroeconomic Research,” *Journal of Business & Economic Statistics*, 34, 574-589. · [DOI 10.1080/07350015.2015.1086655](https://doi.org/10.1080/07350015.2015.1086655) (2) McCracken, Michael W. and Serena Ng (2021): “FRED-QD: A quarterly database for macroeconomic research,” *Federal Reserve Bank of St. Louis Review*, 1-44. · [DOI 10.20955/r.103.1-44](https://doi.org/10.20955/r.103.1-44)

---

### Example 14.1

**Depends on:** Definition 14.2

**Statement.**
**Example 14.1** $Y _ {t}=e _ {t}+\theta e _ {t-1}$.

**Note (addendum).** Mathematical completion: Under the standing assumption that $(e _ t) _ {t \in ℤ}$ is i.i.d. in $ℝ$, $(e _ t) _ {t \in ℤ}$ is strictly stationary by `Theorem 14.1`, and since $\phi : ℝ^{ℕ _ 0} \to ℝ$ defined by $\phi(u _ 0, u _ 1, u _ 2, \dots) := u _ 0 + \theta u _ 1$ depends continuously on the first two coordinates (hence is $(ℬ(ℝ)^{\otimes ℕ _ 0}, ℬ(ℝ))$-measurable), $Y _ t = \phi(e _ t, e _ {t-1}, \dots) = e _ t + \theta e _ {t-1}$ is strictly stationary for every $\theta \in ℝ$ by `Theorem 14.2` without requiring $𝔼\vert e _ t\vert \lt \infty$ or $𝔼[e _ t^2] \lt \infty$ (if additionally $𝔼[e _ t] = 0$ and $𝔼[e _ t^2] = \sigma^2 \lt \infty$, $Y _ t$ is also covariance stationary with $\gamma(0) = (1 + \theta^2)\sigma^2$, $\gamma(\pm 1) = \theta\sigma^2$, and $\gamma(k) = 0$ for $\vert k\vert \ge 2$).

**Note.** Illustrates a strictly stationary scalar process under the standing section assumption that e_t is i.i.d. with E[e_t] = 0. Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 135-135; manuscript p. 449.

---

### Example 14.2

**Depends on:** Definition 14.2

**Statement.**
**Example 14.2** $Y _ {t}=Z$ for some random variable $Z$.

**Note (addendum).** Mathematical completion: For any real-valued random variable $Z$ on $(\Omega, ℱ, ℙ)$ (without any moment requirement), setting $Y _ t = Z$ for all $t \in ℤ$ gives $(Y _ t, \dots, Y _ {t+\ell}) = (Z, \dots, Z) = (Y _ 0, \dots, Y _ \ell)$ identically on $\Omega$ for all $t \in ℤ$ and $\ell \in ℕ _ 0$, so $(Y _ t) _ {t \in ℤ}$ is strictly stationary (`Definition 14.2`). However, whenever $Z$ is non-degenerate ($\exists c \in ℝ$ with $0 \lt ℙ(Z \le c) \lt 1$), the shift-invariant event $\lbrace\forall t \in ℤ,\thinspace Y _ t \le c\rbrace = \lbrace Z \le c\rbrace$ has probability strictly between ${0}$ and ${1}$, so $(Y _ t) _ {t \in ℤ}$ is NOT ergodic (`Definition (14.7 time-shift invariant and trivial events)`), and the sample mean $\bar{Y} _ n = Z$ fails to converge in probability to $𝔼[Z]$.

**Note.** Illustrates a strictly stationary scalar process (constant across time). Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 137-137; manuscript p. 449.

---

### Example 14.3

**Depends on:** Definition 14.2

**Statement.**
**Example 14.3** $Y _ {t}=(-1)^{t} Z$ for a random variable $Z$ which is symmetrically distributed about 0 .

**Note (addendum).** Mathematical completion: Symmetry of $Z$ about ${0}$ means $Z \stackrel{d}{=} -Z$. Fix $t \in ℤ$ and $\ell \in ℕ _ 0$: if $t$ is even, $(Y _ t, Y _ {t+1}, \dots, Y _ {t+\ell}) = (Z, -Z, \dots, (-1)^\ell Z) = (Y _ 0, Y _ 1, \dots, Y _ \ell)$; if $t$ is odd, $(Y _ t, Y _ {t+1}, \dots, Y _ {t+\ell}) = (-Z, Z, \dots, (-1)^{\ell+1}Z) = L(-Z)$ where $L : ℝ \to ℝ^{\ell+1}$ is the continuous linear map $z \mapsto (z, -z, \dots, (-1)^\ell z)$, so $-Z \stackrel{d}{=} Z$ implies $L(-Z) \stackrel{d}{=} L(Z) = (Y _ 0, \dots, Y _ \ell)$, proving strict stationarity (`Definition 14.2`). Conversely, if $Z$ is NOT symmetric about ${0}$ ($Z \stackrel{d}{\ne} -Z$), then $Y _ 1 = -Z \stackrel{d}{\ne} Z = Y _ 0$, so strict stationarity fails.

**Note.** Illustrates a strictly stationary scalar process. Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 139-139; manuscript p. 449.

---

### Example 14.4

**Depends on:** Definition 14.2

**Statement.**
**Example 14.4** $Y _ {t}=t$.

**Note (addendum).** Mathematical completion: Viewed as a degenerate deterministic process on $(\Omega, ℱ, ℙ)$, $Y _ t = t$ has marginal point-mass law $\delta _ t$ at time $t$; for $t \ne s$, $ℙ(Y _ t = t) = 1 \ne 0 = ℙ(Y _ s = t)$ and $𝔼[Y _ t] = t$ depends on $t$, so $Y _ t = t$ is neither strictly stationary (`Definition 14.2`) nor covariance stationary (`Definition 14.1`).

**Note.** Illustrates a non-stationary scalar process. Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 143-143; manuscript p. 449.

---

### Example 14.5

**Depends on:** Definition 14.2

**Statement.**
**Example 14.5** $Y _ {t}=(-1)^{t}$.

**Note (addendum).** Mathematical completion: For deterministic $Y _ t = (-1)^t$, the marginal distribution at even $t$ is $\delta _ {1}$ ($𝔼[Y _ {2k}] = 1$) while at odd $t$ it is $\delta _ {-1}$ ($𝔼[Y _ {2k+1}] = -1 \ne 1$), violating time-invariance of both the one-dimensional marginal distribution (`Definition 14.2`) and the mean (`Definition 14.1`); contrast `Example (14.16 oscillatory deterministic component)`, where randomizing the initial phase with probability ${1}/2$ restores stationarity.

**Note.** Illustrates a non-stationary scalar process. Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 145-145; manuscript p. 449.

---

### Example 14.6

**Depends on:** Definition 14.2

**Statement.**
**Example 14.6** $Y _ {t}=\cos (\theta t)$.

**Note (addendum).** Mathematical completion: Non-stationarity of deterministic $Y _ t = \cos(\theta t)$ holds if and only if $\theta \notin 2\pi ℤ$: if $\theta = 2\pi m$ for some $m \in ℤ$, then $Y _ t = \cos(2\pi m t) = 1$ for all $t \in ℤ$, which IS strictly and covariance stationary; whereas if $\theta \notin 2\pi ℤ$, then $𝔼[Y _ 0] = \cos(0) = 1 \gt \cos(\theta) = 𝔼[Y _ 1]$, so the mean and point-mass marginal law $\delta _ {\cos(\theta t)}$ vary with $t$, violating both `Definition 14.1` and `Definition 14.2`.

**Note.** Illustrates a non-stationary scalar process (for non-trivial frequency theta). Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 147-147; manuscript p. 449.

---

### Example 14.7

**Depends on:** Definition 14.2

**Statement.**
**Example 14.7** $Y _ {t}=\sqrt{t} e _ {t}$.

**Note (addendum).** Mathematical completion: Well-posedness of real-valued $Y _ t = \sqrt{t} e _ t$ restricts the time index to $t \in ℕ _ 0$ (or $t \in ℕ$), and non-stationarity additionally requires non-degeneracy $ℙ(e _ 0 = 0) \lt 1$ (if $e _ t = 0$ $ℙ$-a.s., then $Y _ t = 0$ $ℙ$-a.s. is stationary). Whenever $ℙ(e _ 0 = 0) \lt 1$, choose $c \gt 0$ such that $p(r) := ℙ(\vert e _ 0\vert \le r)$ satisfies $p(c/\sqrt{t}) \to p(0) = ℙ(e _ 0 = 0) \lt p(c)$ as $t \to \infty$, so $ℙ(\vert Y _ t\vert \le c) = ℙ(\vert e _ t\vert \le c/\sqrt{t}) = p(c/\sqrt{t})$ depends on $t$ (and if $0 \lt \mathop{\mathrm{var}}\nolimits[e _ t] = \sigma^2 \lt \infty$, $\mathop{\mathrm{var}}\nolimits[Y _ t] = t\sigma^2$ grows linearly in $t$), violating both `Definition 14.2` and `Definition 14.1`.

**Note.** Illustrates a non-stationary scalar process under the standing section assumption that e_t is i.i.d. with E[e_t] = 0. Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 149-149; manuscript p. 449.

---

### Example 14.8

**Depends on:** Definition 14.2

**Statement.**
**Example 14.8** $Y _ {t}=e _ {t}+t^{-1 / 2} e _ {t-1}$.

**Note (addendum).** Mathematical completion: Well-posedness of $Y _ t = e _ t + t^{-1/2}e _ {t-1}$ requires restricting $t$ to positive integers $t \in ℕ = \lbrace1, 2, \dots\rbrace$, and non-stationarity requires non-degeneracy $ℙ(e _ 0 = 0) \lt 1$ (otherwise $Y _ t \equiv 0$ $ℙ$-a.s. is stationary). Under i.i.d. $e _ t$ with $ℙ(e _ 0 = 0) \lt 1$, let $\varphi(s) := 𝔼[e^{is e _ 0}]$ be the characteristic function of $e _ 0$; if $Y _ t$ were strictly stationary on $ℕ$, then $\vert\varphi(s/t^{1/2})\vert\vert\varphi(s)\vert = \vert 𝔼[e^{is Y _ t}]\vert = \vert\varphi(s)\vert^2$ for all $t \ge 1$ and $s \in ℝ$, and choosing $s \ne 0$ near ${0}$ where $0 \lt \vert\varphi(s)\vert \lt 1$ (valid since $e _ 0$ is non-degenerate; Billingsley (1995, Theorem 26.2) / Lukacs characteristic-function modulus bound) while letting $t \to \infty$ gives $\vert\varphi(s)\vert = \vert\varphi(s)\vert^2$, a contradiction (and when $0 \lt \mathop{\mathrm{var}}\nolimits[e _ t] = \sigma^2 \lt \infty$, $\mathop{\mathrm{var}}\nolimits[Y _ t] = (1 + t^{-1})\sigma^2$ and $\mathop{\mathrm{cov}}\nolimits(Y _ t, Y _ {t-1}) = t^{-1/2}\sigma^2$ depend on $t$, although $Y _ t$ is *asymptotically* stationary as $t \to \infty$).

**Note.** Illustrates a non-stationary scalar process under the standing section assumption that e_t is i.i.d. with E[e_t] = 0. Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 151-151; manuscript p. 449.

**Note (references).** (1) Billingsley, Patrick (1995): *Probability and Measure*, Third Edition, New York: Wiley. · [ISBN 0-471-00710-2](https://openlibrary.org/isbn/0471007102)

---

### Example 14.9

**Depends on:** Definition 14.2

**Statement.**
**Example 14.9** $Y _ {t}=Y _ {t-1}+e _ {t}$ with $Y _ {0}=0$.

**Note (addendum).** Mathematical completion: Recursively unrolling $Y _ t = Y _ {t-1} + e _ t$ for $t \ge 1$ from $Y _ 0 = 0$ yields the partial-sum process $Y _ t = \sum _ {j=1}^t e _ j$ on $t \in ℕ _ 0$. Non-stationarity requires non-degeneracy $ℙ(e _ 1 = 0) \lt 1$ (if $e _ t = 0$ $ℙ$-a.s., $Y _ t \equiv 0$ is stationary): whenever $ℙ(e _ 1 = 0) \lt 1$, $Y _ 0 = 0$ is degenerate whereas $Y _ 1 = e _ 1$ is non-degenerate, so $Y _ 0 \stackrel{d}{\ne} Y _ 1$ (and on $t \ge 1$, $\vert 𝔼[e^{is Y _ t}]\vert = \vert 𝔼[e^{is e _ 1}]\vert^t$ varies strictly with $t$ for small $s \ne 0$; if $0 \lt \mathop{\mathrm{var}}\nolimits[e _ t] = \sigma^2 \lt \infty$, $\mathop{\mathrm{var}}\nolimits[Y _ t] = t\sigma^2$ diverges as $t \to \infty$).

**Note.** Illustrates a non-stationary scalar process under the standing section assumption that e_t is i.i.d. with E[e_t] = 0. Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 153-153; manuscript p. 449.

---

### Example (14.10 MDS that is not iid)

**Depends on:** Definition 14.4, Definition (14.9 information set and conditional expectation)

**Statement.**
To show that the reverse is not true let $u _ {t}$ be i.i.d. $\mathrm{N}(0,1)$ and set

$$
    e _ {t}=u _ {t} u _ {t-1} . \qquad (14.11)
$$

By the conditioning theorem

$$
    𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=u _ {t-1} 𝔼\left[u _ {t} \mid ℱ _ {t-1}\right]=0
$$

so $e _ {t}$ is a MDS. The process (14.11) is not, however, i.i.d. One way to see this is to calculate the first autocovariance of $e _ {t}^{2}$, which is

$$
    \begin{aligned}
    \mathop{\mathrm{cov}}\nolimits\left(e _ {t}^{2}, e _ {t-1}^{2}\right) & =𝔼\left[e _ {t}^{2} \mkern0mu e _ {t-1}^{2}\right]-𝔼\left[e _ {t}^{2}\right] 𝔼\left[e _ {t-1}^{2}\right] \cr
    & =𝔼\left[u _ {t}^{2}\right] 𝔼\left[u _ {t-1}^{4}\right] 𝔼\left[u _ {t-2}^{2}\right]-1 \cr
    & =2 \neq 0 .
    \end{aligned}
$$

Since the covariance is non-zero, $e _ {t}$ is not an independent sequence. Thus $e _ {t}$ is a MDS but not i.i.d.

**Note (addendum).** Mathematical completion: Here $ℱ _ {t-1} := \sigma(u _ {t-1}, u _ {t-2}, \dots)$. Because $u _ t \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, $u _ {t-1}$ is $ℱ _ {t-1}$-measurable, $u _ t$ is independent of $ℱ _ {t-1}$, and $𝔼\vert e _ t\vert = (𝔼\vert u _ 0\vert)^2 = 2/\pi \lt \infty$, so pull-out of $ℱ _ {t-1}$-measurable factors gives $𝔼[e _ t \mid ℱ _ {t-1}] = u _ {t-1}𝔼[u _ t \mid ℱ _ {t-1}] = u _ {t-1}𝔼[u _ t] = 0$ $ℙ$-a.s. (and by the tower property, $𝔼[e _ t \mid \sigma(e _ {t-1}, e _ {t-2}, \dots)] = 0$ also holds). Using the fourth moment $𝔼[u _ {t-1}^4] = 3$ of $\mathrm{N}(0, 1)$ and mutual independence of $(u _ t, u _ {t-1}, u _ {t-2})$, $𝔼[e _ t^2] = 𝔼[u _ t^2]𝔼[u _ {t-1}^2] = 1$ and $𝔼[e _ t^2 e _ {t-1}^2] = 𝔼[u _ t^2 u _ {t-1}^4 u _ {t-2}^2] = 1 \cdot 3 \cdot 1 = 3$, confirming $\mathop{\mathrm{cov}}\nolimits(e _ t^2, e _ {t-1}^2) = 3 - 1 = 2 \ne 0$.

**Note.** Section 14.10 Martingale Difference Sequences. Source passage: Ch_14/Ch_14.md, lines 333-355; manuscript p. 455.

---

### Example (14.10 serially uncorrelated non-MDS)

**Depends on:** Definition 14.4, Definition (14.9 information set and conditional expectation)

**Statement.**
A process that is serially uncorrelated, however, is not necessarily a MDS. Take the process $e _ {t}=u _ {t}+$ $u _ {t-1} u _ {t-2}$ with $u _ {t}$ i.i.d. $\mathrm{N}(0,1)$. The process $e _ {t}$ is not a MDS because $𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=u _ {t-1} u _ {t-2} \neq 0$. However,

$$
    \begin{aligned}
    \mathop{\mathrm{cov}}\nolimits\left(e _ {t}, e _ {t-1}\right) & =𝔼\left[e _ {t} e _ {t-1}\right] \cr
    & =𝔼\left[\left(u _ {t}+u _ {t-1} u _ {t-2}\right)\left(u _ {t-1}+u _ {t-2} u _ {t-3}\right)\right] \cr
    & =𝔼\left[u _ {t} u _ {t-1}+u _ {t} u _ {t-2} u _ {t-3}+u _ {t-1}^{2} u _ {t-2}+u _ {t-1} u _ {t-2}^{2} u _ {t-3}\right] \cr
    & =𝔼\left[u _ {t}\right] 𝔼\left[u _ {t-1}\right]+𝔼\left[u _ {t}\right] 𝔼\left[u _ {t-2}\right] 𝔼\left[u _ {t-3}\right] \cr
    & +𝔼\left[u _ {t-1}^{2}\right] 𝔼\left[u _ {t-2}\right]+𝔼\left[u _ {t-1}\right] 𝔼\left[u _ {t-2}^{2}\right] 𝔼\left[u _ {t-3}\right] \cr
    & =0 .
    \end{aligned}
$$

Similarly, $\mathop{\mathrm{cov}}\nolimits\left(e _ {t}, e _ {t-k}\right)=0$ for $k \neq 0$. Thus $e _ {t}$ is serially uncorrelated.

**Note (addendum).** Mathematical completion: For $e _ t = u _ t + u _ {t-1}u _ {t-2}$ with $u _ t \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1)$, the printed proof shows $𝔼[e _ t \mid ℱ _ {t-1}^u] = u _ {t-1}u _ {t-2} \ne 0$ relative to the larger shock filtration $ℱ _ {t-1}^u := \sigma(u _ {t-1}, u _ {t-2}, \dots)$. Crucially, $e _ t$ also fails to be an MDS with respect to its *own* natural filtration $ℱ _ {t-1}^e := \sigma(e _ {t-1}, e _ {t-2}, \dots)$: multiplying $e _ t = u _ t + u _ {t-1}u _ {t-2}$ by the $ℱ _ {t-1}^e$-measurable product $e _ {t-1}e _ {t-2} = (u _ {t-1} + u _ {t-2}u _ {t-3})(u _ {t-2} + u _ {t-3}u _ {t-4})$ and taking expectations, every cross-term containing an odd power of $u _ t$, $u _ {t-3}$, or $u _ {t-4}$ vanishes by independence and $𝔼[u _ s] = 0$, leaving $𝔼[e _ t e _ {t-1}e _ {t-2}] = 𝔼[(u _ {t-1}u _ {t-2}) \cdot u _ {t-1} \cdot u _ {t-2}] = 𝔼[u _ {t-1}^2]𝔼[u _ {t-2}^2] = 1 \ne 0$; by the tower property, $𝔼\big[𝔼[e _ t \mid ℱ _ {t-1}^e]e _ {t-1}e _ {t-2}\big] = 1 \ne 0$, proving $ℙ(𝔼[e _ t \mid ℱ _ {t-1}^e] \ne 0) \gt 0$, whereas for all $k \ge 1$, $\mathop{\mathrm{cov}}\nolimits(e _ t, e _ {t-k}) = 0$ (for $k = 2$, $𝔼[(u _ t + u _ {t-1}u _ {t-2})(u _ {t-2} + u _ {t-3}u _ {t-4})] = 0$, and for $k \ge 3$ the index sets $\lbrace t, t-1, t-2\rbrace$ and $\lbrace t-k, t-k-1, t-k-2\rbrace$ are disjoint).

**Note.** Section 14.10 Martingale Difference Sequences. Source passage: Ch_14/Ch_14.md, lines 371-384; manuscript p. 456.

---

### Example (14.10 conditionally heteroskedastic MDS and non-iid homoskedastic MDS)

**Depends on:** Definition 14.4, Definition 14.5, Example (14.10 MDS that is not iid)

**Statement.**
The reverse is not the case. First, a MDS is not necessarily conditionally homoskedastic. Consider the example $e _ {t}=u _ {t} u _ {t-1}$ given previously which we showed is a MDS. It is not conditionally homoskedastic, however, because

$$
    𝔼\left[e _ {t}^{2} \mid ℱ _ {t-1}\right]=u _ {t-1}^{2} 𝔼\left[u _ {t}^{2} \mid ℱ _ {t-1}\right]=u _ {t-1}^{2}
$$

which is time-varying. Thus this MDS $e _ {t}$ is conditionally heteroskedastic.
Second, a homoskedastic MDS is not necessarily i.i.d. Consider the following example. Set $e _ {t}=\sqrt{1-2 / \eta _ {t-1}} T _ {t}$, where $T _ {t}$ is distributed as student $t$ with degree of freedom parameter $\eta _ {t-1}=2+e _ {t-1}^{2}$. This is scaled so that $𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=0$ and $𝔼\left[e _ {t}^{2} \mid ℱ _ {t-1}\right]=1$, and is thus a homoskedastic MDS. The conditional distribution of $e _ {t}$ depends on $e _ {t-1}$ through the degree of freedom parameter. Hence $e _ {t}$ is not an independent sequence.

**Note (addendum).** Mathematical completion: In the second construction $e _ t = \sqrt{1 - 2/\eta _ {t-1}}\thinspace T _ t$ where $T _ t \mid ℱ _ {t-1} \sim t(\eta _ {t-1})$ with $\eta _ {t-1} = 2 + e _ {t-1}^2$, note the boundary point $e _ {t-1} = 0$ ($\eta _ {t-1} = 2$): a $\text{Student-}t(\nu)$ variable has finite variance $\mathop{\mathrm{var}}\nolimits[t(\nu)] = \frac{\nu}{\nu - 2}$ if and only if ${\nu \gt 2}$ (at $\nu = 2$, $𝔼[T _ t^2 \mid e _ {t-1} = 0] = \infty$, creating ${0 \cdot \infty}$ in $\sqrt{1 - 2/\eta _ {t-1}}\thinspace T _ t$). Because $t(\nu)$ is absolutely continuous with respect to Lebesgue measure, initializing on $e _ 0 \ne 0$ (or on the stationary Markov distribution) ensures $ℙ(e _ {t-1} = 0) = 0$ for all $t \ge 1$ so $\eta _ {t-1} \gt 2$ $ℙ$-a.s., where $𝔼[e _ t^2 \mid ℱ _ {t-1}] = \big(1 - \frac{2}{\eta _ {t-1}}\big)\frac{\eta _ {t-1}}{\eta _ {t-1} - 2} = 1$ $ℙ$-a.s.; even simpler for everywhere-defined Lean 4 formalization, setting $\eta _ {t-1} := 3 + e _ {t-1}^2 \ge 3 \gt 2$ guarantees $\mathop{\mathrm{var}}\nolimits[T _ t \mid ℱ _ {t-1}] = \frac{\eta _ {t-1}}{\eta _ {t-1} - 2} \in (1, 3]$ pointwise on all of $\Omega$, $𝔼[e _ t \mid ℱ _ {t-1}] = 0$, and $𝔼[e _ t^2 \mid ℱ _ {t-1}] = 1$ everywhere while fourth conditional moments $𝔼[e _ t^4 \mid ℱ _ {t-1}]$ (finite only when $\eta _ {t-1} \gt 4$, i.e., $\vert e _ {t-1}\vert \gt 1$) vary with $e _ {t-1}^2$, proving non-independence.

**Note.** Section 14.10 Martingale Difference Sequences. Source passage: Ch_14/Ch_14.md, lines 397-404; manuscript p. 456.

---

### Example (14.12 Halmos martini mixing illustration)

**Depends on:** Definition (14.12 strong mixing and beta-mixing)

**Statement.**
An intuition concerning mixing can be colorfully illustrated by the following example due to Halmos (1956). A martini is a drink consisting of a large portion of gin and a small part of vermouth. Suppose that you pour a serving of gin into a martini glass, pour a small amount of vermouth on top, and then stir the drink with a swizzle stick. If your stirring process is mixing, with each turn of the stick the vermouth will become more evenly distributed throughout the gin, and asymptotically (as the number of stirs tends to infinity) the vermouth and gin distributions will become independent ${ }^{3}$. If so, this is a mixing process.

**Note.** Section 14.12 Mixing. Source passage: Ch_14/Ch_14.md, lines 461-461; manuscript p. 458.

**Note (references).** (1) Halmos, Paul R. (1956): *Lectures in Ergodic Theory*, Chelsea Publishing. · [2006 reprint ISBN 978-0-8218-4125-9](https://openlibrary.org/isbn/9780821841259) (published as *Lectures on Ergodic Theory*)

---

### Example (14.16 oscillatory deterministic component)

**Depends on:** Definition 14.2, Definition (14.16 deterministic component and non-deterministic process)

**Statement.**
However, it is possible for stationary processes to have more substantive deterministic components. An example is

$$
    \mu _ {t}=\left\lbrace\begin{array}{cr}
    (-1)^{t} & \text { with probability } 1 / 2 \cr
    (-1)^{t+1} & \text { with probability } 1 / 2 .
    \end{array}\right.
$$

This series is strictly stationary, mean zero, and variance one. However, it is perfectly predictable given the previous history as it simply oscillates between -1 and 1.

**Note (addendum).** Mathematical completion: Explicitly, let $\xi \in \lbrace-1, 1\rbrace$ be a Rademacher random variable ($ℙ(\xi = 1) = ℙ(\xi = -1) = 1/2$) on $(\Omega, ℱ, ℙ)$ and set $\mu _ t := (-1)^t \xi$ for $t \in ℤ$. By `Example 14.3` ($\xi \stackrel{d}{=} -\xi$), $(\mu _ t) _ {t \in ℤ}$ is strictly stationary with $𝔼[\mu _ t] = 0$, $\mathop{\mathrm{var}}\nolimits[\mu _ t] = 1$, and $\gamma(k) = (-1)^k$. For every $m \ge 1$, $\mu _ t = (-1)^m \mu _ {t-m} \in ℳ _ {t-m}$, so $𝒫 _ {t-m}[\mu _ t] = \mu _ t$ for all $m \ge 1$, $e _ t = \mu _ t - 𝒫 _ {t-1}[\mu _ t] = 0$ ($\sigma^2 = 0$), and $\mu _ t \in ℳ _ {-\infty}$ is purely deterministic. Notably, on its two-point canonical path space $\lbrace\omega _ +, \omega _ -\rbrace$ ($\omega _ \pm = (\pm(-1)^t) _ {t \in ℤ}$, each of probability ${1}/2$), the shift $T$ swaps $\omega _ + \leftrightarrow \omega _ -$, so the only $T$-invariant events are $\emptyset$ and $\lbrace\omega _ +, \omega _ -\rbrace$—hence $(\mu _ t)$ IS ergodic ($\bar{\mu} _ n = O(n^{-1}) \to 0$) yet NOT strong mixing ($\alpha(\ell) = \vert ℙ(\mu _ t = 1, \mu _ {t-\ell} = (-1)^\ell) - \frac{1}{4}\vert = \frac{1}{4} \not\to 0$).

**Note.** Section 14.16 The Wold Decomposition. Source passage: Ch_14/Ch_14.md, lines 628-637; manuscript p. 462.

---

### Example (14.18 MA(1) and infinite product root bounds)

**Depends on:** Theorem 14.19, Definition (14.18 infinite-order autoregressive representation and polynomial roots)

**Statement.**
To understand the restriction on the roots of $b(z)$ consider the simple case $b(z)=1-b _ {1} z$. (Below we call this a MA(1) model.) The requirement $\vert b(z)\vert \geq \delta$ for $\vert z\vert \leq 1$ means ${ }^{5}\left\vert b _ {1}\right\vert \leq 1-\delta$. Thus the assumption in Theorem 14.19 bounds the coefficient strictly below 1. Now consider an infinite polynomial case $b(z)=\prod _ {j=1}^{\infty}\left(1-b _ {j} z\right)$. The assumption in Theorem 14.19 requires $\sup _ {j}\left\vert b _ {j}\right\vert\lt1$.

**Note (addendum).** Mathematical completion: Two mathematical refinements are required here: (1) For $b(z) = 1 - b _ 1 z$ ($b _ 1 \in ℂ$), $\min _ {\vert z\vert \le 1} \vert1 - b _ 1 z\vert$ equals $1 - \vert b _ 1\vert$ when $\vert b _ 1\vert \le 1$ (attained at $z = e^{-i\arg b _ 1}$), whereas if $\vert b _ 1\vert \gt 1$ then $b(1/b _ 1) = 0$ lies inside $\vert z\vert \lt 1$; hence ${\exists \delta \gt 0}$ such that $\vert1 - b _ 1 z\vert \ge \delta$ for all $\vert z\vert \le 1$ iff $\vert b _ 1\vert \le 1 - \delta \lt 1$. (2) *Crucial infinite-product convergence condition*: For $b(z) = \prod _ {j=1}^\infty (1 - b _ j z)$, the stated condition $\sup _ j \vert b _ j\vert \lt 1$ is NECESSARY (if $\vert b _ {j _ 0}\vert \ge 1$, the factor $1 - b _ {j _ 0}z$ vanishes at $z = b _ {j _ 0}^{-1} \in \overline{𝔻}$) but NOT SUFFICIENT for the infinite product to converge or satisfy `Theorem 14.19`! Counterexample: if $b _ j = 1/2$ for all $j \ge 1$, then $\sup _ j \vert b _ j\vert = 1/2 \lt 1$, yet $\prod _ {j=1}^N (1 - z/2) = (1 - z/2)^N \to 0$ at $z = 1$ (violating $\vert b(1)\vert \ge \delta \gt 0$) and diverges for $z = -1$ ($(3/2)^N \to \infty$)! By standard infinite-product theory in Rudin (1987, Theorem 15.6), $\prod _ {j=1}^\infty (1 - b _ j z)$ converges uniformly on $\overline{𝔻}$ to a zero-free function in the Wiener algebra $𝒲 _ 0$ satisfying `Theorem 14.19` (at $s = 0$) when BOTH $\sup _ {j \ge 1} \vert b _ j\vert \lt 1$ AND $\sum _ {j=1}^\infty \vert b _ j\vert \lt \infty$ (under which $\Vert b\Vert _ {𝒲 _ 0} \le \prod _ {j=1}^\infty (1 + \vert b _ j\vert) \le \exp(\sum _ {j=1}^\infty \vert b _ j\vert) \lt \infty$ and $\inf _ {\vert z\vert \le 1} \vert b(z)\vert \ge \prod _ {j=1}^\infty (1 - \vert b _ j\vert) \gt 0$).

**Note.** Section 14.18 Autoregressive Wold Representation. Source passage: Ch_14/Ch_14.md, lines 690-690; manuscript p. 463.

**Note (references).** (1) Rudin, Walter (1987): *Real and Complex Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054234-1](https://openlibrary.org/isbn/0070542341)

---

### Example (14.20 simulated white noise and MA(8) smoothing)

**Depends on:** Definition 14.6, Definition (14.20 MA(1) and MA(q) processes)

**Statement.**
To illustrate, Figure 14.3(a) displays a plot of a simulated white noise (i.i.d. $\mathrm{N}(0,1)$ ) process with $n=120$ observations. Figure 14.3(b) displays a plot of a MA(8) process constructed with the same innovations, with $\theta _ {j}=1, j=1, \ldots, 8$. You can see that the white noise has no predictable behavior while the MA(8) is smooth.

*[Figure 14.3: image not reproduced; see manuscript p. 466.]*
Figure 14.3: White Noise and MA(8)

**Note.** Section 14.20 Moving Average Processes. Source passage: Ch_14/Ch_14.md, lines 763-766; manuscript p. 465-466.

---

### Example (14.22 employment law of motion and simulated AR(1))

**Depends on:** Definition (14.22 AR(1) process and autoregressive polynomial)

**Statement.**
As a simple motivating example let $Y _ {t}$ be is the employment level (number of jobs) in an economy. Suppose that a fixed fraction $1-\alpha _ {1}$ of employees lose their job and a random number $u _ {t}$ of new employees are hired each period. Setting $\alpha _ {0}=𝔼\left[u _ {t}\right]$ and $e _ {t}=u _ {t}-\alpha _ {0}$, this implies the law of motion (14.25).

To illustrate the behavior of the AR(1) process, Figure 14.4 plots two simulated AR(1) processes. Each is generated using the white noise process $e _ {t}$ displayed in Figure 14.3(a). The plot in Figure 14.4(a) sets $\alpha _ {1}=0.5$ and the plot in Figure 14.4(b) sets $\alpha _ {1}=0.95$. You can see how both are more smooth than the white noise process and that the smoothing increases with $\alpha$.

*[Figure 14.4: image not reproduced; see manuscript p. 467.]*
Figure 14.4: AR(1) Processes

**Referenced equations:**

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+e _ {t} \qquad (14.25)
$$

**Note (printed slip).** The second paragraph prints 'smoothing increases with $\alpha$'; read $\alpha _ {1}$, the autoregressive slope parameter of (14.25).

**Note.** Section 14.22 First-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 798-803; manuscript p. 466-467.

---

### Example (14.23 simulated random walk processes)

**Depends on:** Definition (14.23 random walk and explosive AR(1) processes)

**Statement.**
*[Figure 14.5: image not reproduced; see manuscript p. 470.]*
Figure 14.5: Random Walk Processes

To illustrate, Figure 14.5 plots two independent random walk processes. The plot in panel (a) uses the innovations from Figure 14.3(a). The plot in panel (b) uses an independent set of i.i.d. N(0,1) errors. You can see that the plot in panel (a) appears similar to the MA(8) and AR(1) plots in the sense that the series is smooth with long swings, but the difference is that the series does not return to a long-term mean. It appears to have drifted down over time. The plot in panel (b) appears to have quite different behavior, falling dramatically over a 5-year period, and then appearing to stabilize. These are both common behaviors of random walk processes.

**Note.** Section 14.23 Unit Root and Explosive AR(1) Processes. Source passage: Ch_14/Ch_14.md, lines 971-974; manuscript p. 470.

---

### Example (14.24 Samuelson multiplier-accelerator AR(2) model)

**Depends on:** Definition (14.24 AR(2) process and companion VAR(1) form), Theorem 14.22

**Statement.**
As a motivating example consider the multiplier-accelerator model of Samuelson (1939). It might be a bit dated as a model but it is simple so hopefully makes the point. Aggregate output (in an economy with no trade) is defined as $Y _ {t}=\mathit{Consumption} _ {t}+\mathit{Investment} _ {t}+\mathit{Gov} _ {t}$. Suppose that individuals make their consumption decisions on the previous period's income $\mathit{Consumption} _ {t}=b Y _ {t-1}$, firms make their investment decisions on the change in consumption $\mathit{Investment} _ {t}=d \Delta C _ {t}$, and government spending is random $\mathit{Gov} _ {t}=a+e _ {t}$. Then aggregate output follows

$$
    Y _ {t}=a+b(1+d) Y _ {t-1}-b d Y _ {t-2}+e _ {t} \qquad (14.32)
$$

which is an AR(2) process.

Take the Samuelson multiplier-accelerator model (14.32). You can calculate that (14.35)-(14.37) are satisfied (and thus the process is strictly stationary) if $0 \leq b\lt1$ and $0 \leq d \leq 1$, which are reasonable restrictions on the model parameters. The most important restriction is $b\lt1$, which in the language of old-school macroeconomics is that the marginal propensity to consume out of income is less than one.

Again, take the Samuelson multiplier-accelerator model (14.32). You can calculate that if $b \geq 0$, the model has real eigenvalues iff $b \geq 4 d /(1+d)^{2}$, which holds for $b$ large and $d$ small, which are "stable" parameterizations. On the other hand, the model has complex eigenvalues (and thus oscillations) for sufficiently small $b$ and large $d$.

**Referenced equations:**

$$
    \begin{aligned}
    \alpha _ {1}+\alpha _ {2} & \lt1  \qquad (14.35)
    \end{aligned}
$$

$$
    \begin{aligned}
    \alpha _ {2}-\alpha _ {1} & \lt1  \qquad (14.36)
    \end{aligned}
$$

$$
    \begin{aligned}
    \alpha _ {2} & \gt-1 . \qquad (14.37)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Verify both parameter-region claims algebraically for (14.32), where $\alpha _ 1 = b(1 + d)$ and $\alpha _ 2 = -bd$: (1) *Stationarity triangle (14.35)–(14.37)*: Assume $0 \le b \lt 1$ and $0 \le d \le 1$. Then (14.35) $\alpha _ 1 + \alpha _ 2 = b(1 + d) - bd = b \lt 1$; (14.36) $\alpha _ 2 - \alpha _ 1 = -bd - b(1 + d) = -b(1 + 2d) \le 0 \lt 1$ (since $b \ge 0, d \ge 0$); and (14.37) $\alpha _ 2 = -bd \ge -b \gt -1$ (since $0 \le d \le 1 \implies bd \le b \lt 1$). In fact, for $b \ge 0$ and $d \ge 0$, (14.35)–(14.37) hold iff $b \lt 1$ and $bd \lt 1$ (so $d \gt 1$ is also stationary provided $bd \lt 1$!). Under `Theorem 14.22`, strict stationarity additionally requires $(e _ t) _ {t \in ℤ}$ to be strictly stationary with $𝔼\vert e _ t\vert \lt \infty$. (2) *Real vs complex eigenvalues*: The characteristic polynomial of the companion matrix is $\lambda^2 - b(1 + d)\lambda + bd = 0$, with discriminant $\Delta := b^2(1 + d)^2 - 4bd = b[b(1 + d)^2 - 4d]$. Note the boundary corner case $b = 0$: at $b = 0$ and $d \gt 0$, $\Delta = 0 \ge 0$ gives the repeated real eigenvalue $\lambda = 0$ even though $b = 0 \lt \frac{4d}{(1 + d)^2}$! Thus the exact equivalence is: for $b \gt 0$ (and $d \ge -1$), $𝑨$ has real eigenvalues (${\Delta \ge 0}$) iff $b \ge \frac{4d}{(1 + d)^2}$ (and strictly complex conjugate eigenvalues iff $0 \lt b \lt \frac{4d}{(1 + d)^2}$, which requires $d \gt 0$), while $b = 0$ trivially yields real eigenvalue $\lambda = 0$.

**Note.** Section 14.24 Second-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 990-996, 1064-1064, 1068-1068; manuscript p. 471-473.

**Note (references).** (1) Samuelson, Paul A. (1939): “Interactions between the multiplier analysis and the principle of acceleration,” *Review of Economic Statistics*, 21, 75-78. · [DOI 10.2307/1927758](https://doi.org/10.2307/1927758)

---

### Example (14.24 simulated AR(2) processes)

**Depends on:** Definition (14.24 AR(2) process and companion VAR(1) form), Theorem 14.22

**Statement.**
*[Figure 14.7: image not reproduced; see manuscript p. 473.]*
Figure 14.7: AR(2) Processes

To illustrate, Figure 14.7 displays two simulated AR(2) processes. The plot in panel (a) sets $\alpha _ {1}=\alpha _ {2}=$ 0.4. These coefficients produce real factors so the process displays behavior similar to that of the AR(1) processes. The plot in panel (b) sets $\alpha _ {1}=1.3$ and $\alpha _ {2}=-0.8$. These coefficients produce complex factors so the process displays oscillations.

**Note (addendum).** Mathematical completion: Check both parameterizations via `Theorem 14.22`: (a) For $\alpha _ 1 = \alpha _ 2 = 0.4$, $\alpha _ 1 + \alpha _ 2 = 0.8 \lt 1$, $\alpha _ 2 - \alpha _ 1 = 0 \lt 1$, $\alpha _ 2 = 0.4 \gt -1$, and the discriminant $\Delta = \alpha _ 1^2 + 4\alpha _ 2 = 0.16 + 1.60 = 1.76 \gt 0$ yields real eigenvalues $\lambda _ {1,2} = \frac{0.4 \pm \sqrt{1.76}}{2} \approx (0.8633, -0.4633) \in (-1, 1)$ (roots $z _ {1,2} = \lambda _ {1,2}^{-1} \approx (1.1583, -2.1583)$ outside $[-1, 1]$). (b) For $\alpha _ 1 = 1.3$ and $\alpha _ 2 = -0.8$, $\alpha _ 1 + \alpha _ 2 = 0.5 \lt 1$, $\alpha _ 2 - \alpha _ 1 = -2.1 \lt 1$, $\alpha _ 2 = -0.8 \gt -1$, and $\Delta = 1.69 - 3.20 = -1.51 \lt 0$ yields complex conjugate eigenvalues $\lambda _ {1,2} = 0.65 \pm i\frac{\sqrt{1.51}}{2}$ with modulus $\vert\lambda _ {1,2}\vert = \sqrt{-\alpha _ 2} = \sqrt{0.8} \approx 0.8944 \lt 1$, producing damped sinusoidal impulse responses of period $2\pi/\arccos(0.65/\sqrt{0.8}) \approx 8.31$ periods.

**Note.** Section 14.24 Second-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 1074-1077; manuscript p. 473.

---

### Example (14.28 Andrews discrete-error non-mixing AR(1))

**Depends on:** Definition (14.12 strong mixing and beta-mixing), Definition (14.22 AR(1) process and autoregressive polynomial)

**Statement.**
In fact, a simple AR(1) is not necessarily mixing. A counter-example was developed by Andrews (1984). He showed that if the error $e _ {t}$ has a two-point discrete distribution then an AR(1) is not strong mixing. The reason is that a discrete innovation combined with the autoregressive structure means that by observing $Y _ {t}$ you can deduce with near certainty the past history of the shocks $e _ {t}$. The example seems rather special but shows the need to be careful with the theory. The intuition stemming from Andrews' example is that for an autoregressive process to be mixing it is necessary for the errors $e _ {t}$ to be continuous.

**Note (addendum).** Mathematical completion: Give the complete dyadic-expansion proof of Andrews (1984) (see also Davidson (1994, Theorem 14.7)). Let $(b _ t) _ {t \in ℤ}$ be i.i.d. $\mathrm{Bernoulli}(1/2)$ random variables ($ℙ(b _ t = 0) = ℙ(b _ t = 1) = 1/2$), set centered innovations $e _ t := b _ t - \frac{1}{2} \in \lbrace-1/2, 1/2\rbrace$ ($𝔼[e _ t] = 0$), and consider the causal stationary $\mathop{\mathrm{AR}}\nolimits(1)$ process $Y _ t = \frac{1}{2}Y _ {t-1} + e _ t$ ($\alpha _ 1 = 1/2 \in (-1, 1)$, strictly stationary and ergodic by `Theorem 14.21`). Shifting by ${1}/2$, define $U _ t := \frac{1}{2}(Y _ t + 1) = \sum _ {j=0}^\infty 2^{-(j+1)} b _ {t-j} \in [0, 1]$ $ℙ$-a.s., which is a continuous bijection of $Y _ t$ so $\sigma(U _ t) = \sigma(Y _ t) \subseteq ℱ _ t^\infty := \sigma(Y _ s : s \ge t)$. Because $(b _ {t-j}) _ {j \ge 0}$ are i.i.d. fair bits, $U _ t \sim \mathrm{Uniform}[0, 1]$ (its characteristic function is $\prod _ {k=1}^\infty \frac{1 + e^{is 2^{-k}}}{2} = \frac{e^{is} - 1}{is}$), so $U _ t$ falls outside the countable set $D \subset [0, 1]$ of dyadic rationals with probability ${1}$ ($ℙ(U _ t \in D) = 0$). On $[0, 1] \setminus D$, every number $u = \sum _ {k=1}^\infty d _ k(u) 2^{-k}$ has a *unique* binary expansion with Borel-measurable digit functions $d _ k(u) := \lfloor 2^k u \rfloor - 2\lfloor 2^{k-1}u \rfloor \in \lbrace0, 1\rbrace$! Consequently, for EVERY lag ${\ell \ge 1}$, the event $A _ {t,\ell} := \lbrace d _ {\ell+1}(U _ t) = 1\rbrace$ belongs to $\sigma(Y _ t) \subseteq ℱ _ t^\infty$ and satisfies $\mathbb{1} _ {A _ {t,\ell}} = b _ {t-\ell}$ $ℙ$-a.s.! Meanwhile, $b _ {t-\ell} = e _ {t-\ell} + \frac{1}{2} = Y _ {t-\ell} - \frac{1}{2}Y _ {t-\ell-1} + \frac{1}{2}$ is measurable with respect to $ℱ _ {-\infty}^{t-\ell} := \sigma(Y _ s : s \le t - \ell)$, so $B _ {t-\ell} := \lbrace b _ {t-\ell} = 1\rbrace \in ℱ _ {-\infty}^{t-\ell}$ satisfies $A _ {t,\ell} = B _ {t-\ell}$ up to a $ℙ$-null set and $ℙ(A _ {t,\ell}) = ℙ(B _ {t-\ell}) = \frac{1}{2}$. Therefore, for EVERY ${\ell \ge 1}$, $\alpha(\ell) \ge \vert ℙ(A _ {t,\ell} \cap B _ {t-\ell}) - ℙ(A _ {t,\ell})ℙ(B _ {t-\ell})\vert = \big\vert\frac{1}{2} - \frac{1}{4}\big\vert = \frac{1}{4}$ (and since $\alpha(\ell) \le 1/4$ always holds by `Definition (14.12 strong mixing and beta-mixing)`, $\alpha(\ell) = \frac{1}{4} \not\to 0$ identically for all ${\ell \ge 1}$!).

**Note.** Section 14.28 Mixing Properties of Linear Processes. Source passage: Ch_14/Ch_14.md, lines 1231-1231; manuscript p. 476-477.

**Note (references).** (1) Andrews, Donald W. K. (1984): “Non-strong mixing autoregressive processes,” *Journal of Applied Probability*, 21, 930-934. · [DOI 10.2307/3213710](https://doi.org/10.2307/3213710) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Example (14.32 asymptotic distribution of AR(1) without intercept)

**Depends on:** Result (14.22 AR(1) moments and autocorrelations), Theorem 14.31

**Statement.**
A particularly useful insight which can be derived from Theorem 14.31 is to focus on the simple AR(1) with no intercept. In this case $Q=𝔼\left[Y _ {t}^{2}\right]=\sigma^{2} /\left(1-\alpha _ {1}^{2}\right)$ so the asymptotic distribution simplifies to

$$
    \sqrt{n}\left(\widehat{\alpha} _ {1}-\alpha _ {1}\right) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0,1-\alpha _ {1}^{2}\right) .
$$

Thus the asymptotic variance depends only on $\alpha _ {1}$ and is decreasing with $\alpha _ {1}^{2}$. An intuition is that larger $\alpha _ {1}^{2}$ means greater signal and hence greater estimation precision. This result also shows that the asymptotic distribution is non-similar: the variance is a function of the parameter of interest. This means that we can expect (from advanced statistical theory) asymptotic inference to be less accurate than indicated by nominal levels.

**Note (addendum).** Mathematical completion: For causal stationary $Y _ t = \alpha _ 1 Y _ {t-1} + e _ t$ with $\vert\alpha _ 1\vert \lt 1$ and conditionally homoskedastic MDS $e _ t$ ($𝔼[e _ t \mid ℱ _ {t-1}] = 0$, $𝔼[e _ t^2 \mid ℱ _ {t-1}] = \sigma^2 \gt 0$, note $\sigma^2 \gt 0$ is needed so $Q = \frac{\sigma^2}{1 - \alpha _ 1^2} \gt 0$ is invertible!), `Theorem 14.31` (applied to regressor $X _ t = Y _ {t-1}$) gives $V = Q^{-1}\sigma^2 = \big(\frac{\sigma^2}{1 - \alpha _ 1^2}\big)^{-1}\sigma^2 = 1 - \alpha _ 1^2$ (the identical $\mathrm{N}(0, 1 - \alpha _ 1^2)$ slope limit also holds *with* an intercept because in $Y _ t = \alpha _ 0 + \alpha _ 1 Y _ {t-1} + e _ t$,

$$
    𝑸 = \begin{pmatrix} 1 & \mu \cr \mu & \mu^2 + \gamma(0) \end{pmatrix}
$$

has $(2, 2)$ inverse entry $\gamma(0)^{-1} = \frac{1 - \alpha _ 1^2}{\sigma^2}$!). As $\vert\alpha _ 1\vert \uparrow 1$, $1 - \alpha _ 1^2 \downarrow 0$ reflects discontinuity of the limiting law at the unit-root boundary $\alpha _ 1 = 1$, where the scaling jumps from $\sqrt{n}$ to $n$ and the limit switches to the non-Gaussian Dickey-Fuller distribution (`Theorem 16.4`).

**Note.** Section 14.32 Distribution Under Homoskedasticity. Source passage: Ch_14/Ch_14.md, lines 1463-1469; manuscript p. 481-482.

---

### Example (Section 14.39 Illustrations)

**Depends on:** Definition (14.3 differences and growth rates), Definition (14.24 AR(2) process and companion VAR(1) form), Definition (14.30 least squares estimator of AR(p) model), Definition (14.34 covariance matrix estimators for AR(p)), Definition (14.35 HAC and Newey-West covariance matrix estimators), Procedure (14.36 test for no serial correlation), Definition (14.38 AIC for autoregressive order selection)

**Statement.**
We illustrate autoregressive estimation with three empirical examples using U.S. quarterly time series from the FRED-QD data file.

The first example is real GDP growth rates (growth rate of *gdpc1*). We estimate autoregressive models of order 0 through 4 using the sample from 1980-2017 ${ }^{8}$. This is a commonly estimated model in applied macroeconomic practice and is the empirical version of the Samuelson multiplier-accelerator model discussed in Section 14.24. The coefficient estimates, conventional (heteroskedasticity-robust) standard errors, Newey-West (with $M=5$ ) standard errors, and AIC, are displayed in Table 14.1. This sample has 152 observations. The model selected by the AIC criterion is the AR(2). The estimated model has positive and small values for the first two autoregressive coefficients. This means that quarterly output growth rates are positively correlated from quarter to quarter, but only mildly so, and most of the correlation is captured by the first lag. The coefficients of this model are in the real section of Figure 14.6, meaning that the dynamics of the estimated model do not display oscillations. The coefficients of the estimated AR(4) model are nearly identical to the AR(2) model. The conventional and Newey-West standard errors are somewhat different from one another for the AR(0) and AR(4) models, but are nearly identical to one another for the AR(1) and AR(2) models

Table 14.1: U.S. GDP AR Models
| &nbsp; | AR(0) | AR(1) | AR(2) | AR(3) | AR(4) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| $\alpha _ {0}$ | 0.65 | 0.40 | 0.34 | 0.34 | 0.34 |
| &nbsp; | (0.06) | (0.08) | (0.10) | (0.10) | (0.11) |
| &nbsp; | [0.09] | [0.08] | [0.09] | [0.09] | [0.09] |
| $\alpha _ {1}$ | &nbsp; | 0.39 | 0.34 | 0.33 | 0.34 |
| &nbsp; | &nbsp; | (0.09) | (0.10) | (0.10) | (0.10) |
| &nbsp; | &nbsp; | [0.10] | [0.10] | [0.10] | [0.10] |
| $\alpha _ {2}$ | &nbsp; | &nbsp; | 0.14 | 0.13 | 0.13 |
| &nbsp; | &nbsp; | &nbsp; | (0.11) | (0.13) | (0.14) |
| &nbsp; | &nbsp; | &nbsp; | [0.10] | [0.10] | [0.11] |
| $\alpha _ {3}$ | &nbsp; | &nbsp; | &nbsp; | 0.02 | 0.03 |
| &nbsp; | &nbsp; | &nbsp; | &nbsp; | (0.11) | (0.12) |
| &nbsp; | &nbsp; | &nbsp; | &nbsp; | [0.07] | [0.09] |
| $\alpha _ {4}$ | &nbsp; | &nbsp; | &nbsp; | &nbsp; | -0.02 |
| &nbsp; | &nbsp; | &nbsp; | &nbsp; | &nbsp; | (0.12) |
| &nbsp; | &nbsp; | &nbsp; | &nbsp; | &nbsp; | [0.13] |
| AIC | 329 | 306 | 305 | 307 | 309 |


1. Standard errors robust to heteroskedasticity in parenthesis.
2. Newey-West standard errors in square brackets, with $M=5$.

Our second example is real non-durables consumption growth rates $C _ {t}$ (growth rate of *pcndx*). This is motivated by an influential paper by Robert Hall (1978) who argued that the permanent income hypothesis implies that changes in consumption should be unpredictable (martingale differences). To test this model Hall (1978) estimated an AR(4) model. Our estimated regression using the full sample $(n=231)$ is reported in the following equation.

$$
    \widehat{C _ {t}}=\underset{(0.07)}{0.15} C _ {t-1}+\underset{(0.07)}{0.11} C _ {t-2}+\underset{(0.07)}{0.13} C _ {t-3}+\underset{(0.08)}{0.02} C _ {t-4}+\underset{(0.09)}{0.35} .
$$

Here, we report heteroskedasticity-robust standard errors. Hall's hypothesis is that all autoregressive coefficients should be zero. We test this joint hypothesis with an $F$ statistic and find $\mathrm{F}=3.32$ with a p-value of $p=0.012$. This is significant at the 5\% level and close to the 1\% level. The first three autoregressive coefficients appear to be positive, but small, indicating positive serial correlation. This evidence is (mildly) inconsistent with Hall's hypothesis. We report heteroskedasticity-robust standard errors (not Newey-West standard errors) since the purpose was to test the hypothesis of no serial correlation.

Table 14.2: U.S. Inflation AR Models
| &nbsp; | AR(1) | AR(2) | AR(3) | AR(4) | AR(5) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| $\alpha _ {0}$ | 0.004 | 0.003 | 0.003 | 0.003 | 0.003 |
| &nbsp; | (0.034) | (0.032) | (0.032) | (0.032) | (0.032) |
| &nbsp; | [0.023] | [0.028] | [0.029] | [0.031] | [0.032] |
| $\alpha _ {1}$ | -0.26 | -0.36 | -0.36 | -0.36 | -0.37 |
| &nbsp; | (0.08) | (0.07) | (0.07) | (0.07) | (0.07) |
| &nbsp; | [0.05] | [0.07] | [0.07] | [0.07] | [0.07] |
| $\alpha _ {2}$ | &nbsp; | -0.36 | -0.37 | -0.42 | -0.43 |
| &nbsp; | &nbsp; | (0.07) | (0.06) | (0.06) | (0.06) |
| &nbsp; | &nbsp; | [0.06] | [0.05] | [0.07] | [0.07] |
| $\alpha _ {3}$ | &nbsp; | &nbsp; | -0.00 | -0.06 | -0.08 |
| &nbsp; | &nbsp; | &nbsp; | (0.09) | (0.10) | (0.11) |
| &nbsp; | &nbsp; | &nbsp; | [0.09] | [0.12] | [0.13] |
| $\alpha _ {4}$ | &nbsp; | &nbsp; | &nbsp; | -0.16 | -0.18 |
| &nbsp; | &nbsp; | &nbsp; | &nbsp; | (0.08) | (0.08) |
| &nbsp; | &nbsp; | &nbsp; | &nbsp; | [0.09] | [0.09] |
| $\alpha _ {5}$ | &nbsp; | &nbsp; | &nbsp; | &nbsp; | -0.04 |
| &nbsp; | &nbsp; | &nbsp; | &nbsp; | &nbsp; | (0.07) |
| &nbsp; | &nbsp; | &nbsp; | &nbsp; | &nbsp; | [0.06] |
| AIC | 342 | 312 | 314 | 310 | 312 |


1. Standard errors robust to heteroskedasticity in parenthesis.
2. Newey-West standard errors in square brackets, with $M=5$.

The third example is the first difference of CPI inflation (first difference of growth rate of *cpiaucsl*). This is motivated by Stock and Watson (2007) who examined forecasting models for inflation rates. We estimate autoregressive models of order 1 through 8 using the full sample $(n=226)$; we report models 1 through 5 in Table 14.2. The model with the lowest AIC is the AR(4). All four estimated autoregressive coefficients are negative, most particularly the first two. The two sets of standard errors are quite similar for the AR(4) model. There are meaningful differences only for the lower order AR models.

**Note (addendum).** Mathematical completion: Verify the dynamic stability and test algebra in the three empirical examples: (1) *U.S. real GDP growth* $\mathop{\mathrm{AR}}\nolimits(2)$ ($\widehat{\alpha} _ 1 = 0.34$, $\widehat{\alpha} _ 2 = 0.14$): checking `Theorem 14.22`, $\widehat{\alpha} _ 1 + \widehat{\alpha} _ 2 = 0.48 \lt 1$, $\widehat{\alpha} _ 2 - \widehat{\alpha} _ 1 = -0.20 \lt 1$, and $\widehat{\alpha} _ 2 = 0.14 \gt -1$, with positive discriminant $\Delta = 0.34^2 + 4(0.14) = 0.6756 \gt 0$ giving real companion eigenvalues $\frac{0.34 \pm \sqrt{0.6756}}{2} \approx (0.581, -0.241) \in (-1, 1)$ (confirming non-oscillatory decay) and estimated unconditional mean $\frac{\widehat{\alpha} _ 0}{1 - \widehat{\alpha} _ 1 - \widehat{\alpha} _ 2} = \frac{0.34}{0.52} \approx 0.654$, matching the $\mathop{\mathrm{AR}}\nolimits(0)$ sample mean ${0.65}$. (2) *Hall (1978) consumption* $\mathop{\mathrm{AR}}\nolimits(4)$ *test*: Under Hall's martingale-difference null $ℍ _ 0 : 𝔼[C _ t - \alpha _ 0 \mid ℱ _ {t-1}] = 0$, `Theorem 14.33` justifies the heteroskedasticity-robust $F$-version $F = W/4 = 3.32$ ($W = 13.28$), whose $\chi _ 4^2/4$ (or $F _ {4, 226}$) right-tail $p$-value is ${0.010}\text{–}{0.012}$. (3) *CPI inflation change* $\mathop{\mathrm{AR}}\nolimits(4)$ ($\widehat{\alpha} _ 1 = -0.36, \widehat{\alpha} _ 2 = -0.42, \widehat{\alpha} _ 3 = -0.06, \widehat{\alpha} _ 4 = -0.16$): $\widehat{\alpha}(1) = 1 - (-0.36 - 0.42 - 0.06 - 0.16) = 2.00 \gt 0$, and all four companion eigenvalues have moduli $\approx (0.713, 0.713, 0.561, 0.561) \lt 1$, confirming causal stationarity (`Theorem 14.23`).

**Note.** Section 14.39 Illustrations. Source passage: Ch_14/Ch_14.md, lines 1679-1742; manuscript p. 487-489.

**Note (references).** (1) Hall, Robert E. (1978): “Stochastic implications of the life cycle-permanent income hypothesis: theory and evidence,” *Journal of Political Economy*, 86, 971-987. · [DOI 10.1086/260724](https://doi.org/10.1086/260724) (2) Stock, James H. and Mark W. Watson (2007): “Why has U.S. inflation become harder to forecast?,” *Journal of Money, Credit and Banking*, 39, 3-33. · [DOI 10.1111/j.1538-4616.2007.00014.x](https://doi.org/10.1111/j.1538-4616.2007.00014.x)

---

### Example (Section 14.43 Illustration)

**Depends on:** Definition (14.3 differences and growth rates), Definition (14.35 HAC and Newey-West covariance matrix estimators), Definition (14.41 static distributed lag and AR-DL models)

**Statement.**
We illustrate the models described in the previous section using a classical Phillips curve for inflation prediction. A. W. Phillips (1958) famously observed that the unemployment rate and the wage inflation rate are negatively correlated over time. Equations relating the inflation rate, or the change in the inflation rate, to macroeconomic indicators such as the unemployment rate are typically described as "Phillips curves". A simple Phillips curve takes the form

$$
    \Delta \pi _ {t}=\alpha+\beta U _ {t}+e _ {t} \qquad (14.58)
$$

where $\pi _ {t}$ is price inflation and $U _ {t}$ is the unemployment rate. This specification relates the change in inflation in a given period to the level of the unemployment rate in the previous period.

The least squares estimate of (14.58) using U.S. quarterly series from FRED-QD is reported in the first column of Table 14.3. Both heteroskedasticity-robust and Newey-West standard errors are reported. The Newey-West standard errors are the appropriate choice since the estimated equation is static - no modeling of the serial correlation. In this example the measured impact of the unemployment rate on inflation appears minimal. The estimate is consistent with a small effect of the unemployment rate on the inflation rate but it is not precisely estimated.

A distributed lag (DL) model takes the form

$$
    \Delta \pi _ {t}=\alpha+\beta _ {1} U _ {t-1}+\beta _ {2} U _ {t-2}+\cdots+\beta _ {q} U _ {t-q}+e _ {t} . \qquad (14.59)
$$

The least squares estimate of (14.59) is reported in the second column of Table 14.3. The estimates are quite different from the static model. We see large negative impacts in the first and third periods, countered by a large positive impact in the second period. The model suggests that the unemployment rate has a strong impact on the inflation rate but the long-run impact is mitigated. The long-run multiplier is reported at the bottom of the column. The point estimate of -0.022 is quite small and similar to the static estimate. It implies that an increase in the unemployment rate by 5 percentage points (a typical recession) decreases the long-run annual inflation rate by about a half of a percentage point.

An AR-DL takes the form

$$
    \Delta \pi _ {t}=\alpha _ {0}+\alpha _ {1} \Delta \pi _ {t-1}+\cdots+\alpha _ {p} \Delta \pi _ {t-p}+\beta _ {1} U _ {t-1}+\cdots+\beta _ {q} U _ {t-q}+e _ {t} . \qquad (14.60)
$$

The least squares estimate of (14.60) is reported in the third column of Table 14.3. The coefficient estimates are similar to those from the distributed lag model. The point estimate of the long-run multiplier is also nearly identical but with a smaller standard error.

Table 14.3: Phillips Curve Regressions
| &nbsp; | Static Model | DL Model | AR-DL Model |
| :--- | :--- | :--- | :--- |
| $U _ {t}$ | -0.023 | &nbsp; | &nbsp; |
| &nbsp; | (0.025) | &nbsp; | &nbsp; |
| &nbsp; | [0.017] | &nbsp; | &nbsp; |
| $U _ {t-1}$ | &nbsp; | -0.59 | -0.62 |
| &nbsp; | &nbsp; | (0.20) | (0.16) |
| &nbsp; | &nbsp; | [0.16] | [0.12] |
| $U _ {t-2}$ | &nbsp; | 1.14 | 0.88 |
| &nbsp; | &nbsp; | (0.29) | (0.25) |
| &nbsp; | &nbsp; | [0.28] | [0.21] |
| $U _ {t-3}$ | &nbsp; | -0.68 | -0.36 |
| &nbsp; | &nbsp; | (0.22) | (0.25) |
| &nbsp; | &nbsp; | [0.25] | [0.24] |
| $U _ {t-4}$ | &nbsp; | 0.12 | 0.05 |
| &nbsp; | &nbsp; | (0.11) | (0.12) |
| &nbsp; | &nbsp; | [0.11] | [0.12] |
| $\pi _ {t-1}$ | &nbsp; | &nbsp; | -0.43 |
| &nbsp; | &nbsp; | &nbsp; | (0.08) |
| &nbsp; | &nbsp; | &nbsp; | [0.08] |
| $\pi _ {t-2}$ | &nbsp; | &nbsp; | -0.47 |
| &nbsp; | &nbsp; | &nbsp; | (0.10) |
| &nbsp; | &nbsp; | &nbsp; | [0.09] |
| $\pi _ {t-3}$ | &nbsp; | &nbsp; | -0.14 |
| &nbsp; | &nbsp; | &nbsp; | (0.10) |
| &nbsp; | &nbsp; | &nbsp; | [0.11] |
| $\pi _ {t-4}$ | &nbsp; | &nbsp; | -0.19 |
| &nbsp; | &nbsp; | &nbsp; | (0.08) |
| &nbsp; | &nbsp; | &nbsp; | [0.09] |
| Multiplier | -0.023 | -0.022 | -0.021 |
| &nbsp; | [0.017] | [0.012] | [0.008] |


1. Standard errors robust to heteroskedasticity in parenthesis.
2. Newey-West standard errors in square brackets with $M=5$.

**Note (printed slip).** The prose following static Phillips curve (14.58) ($\Delta \pi _ {t} = \alpha + \beta U _ {t} + e _ {t}$) describes it as relating the change in inflation to the unemployment rate 'in the previous period', whereas (14.58) and Table 14.3 use contemporaneous $U _ {t}$.

**Note (printed slip).** In Table 14.3, the four autoregressive rows of the AR-DL column are labelled $\pi _ {t-1}, \pi _ {t-2}, \pi _ {t-3}, \pi _ {t-4}$, whereas equation (14.60) regresses $\Delta \pi _ {t}$ on lagged inflation changes $\Delta \pi _ {t-1}, \ldots, \Delta \pi _ {t-4}$.

**Note (addendum).** Mathematical completion: Verify the long-run multiplier arithmetic in Table 14.3 from `Definition (14.41 static distributed lag and AR-DL models)`: (1) In the $\mathop{\mathrm{DL}}\nolimits(4)$ column (14.59), the sum of rounded point estimates is $-0.59 + 1.14 - 0.68 + 0.12 = -0.01$ (computed from unrounded OLS estimates as $-0.022$). (2) In the $\mathop{\text{AR-DL}}\nolimits(4, 4)$ column (14.60), $\sum _ {j=1}^4 \widehat{\beta} _ j = -0.62 + 0.88 - 0.36 + 0.05 = -0.05$ and $1 - \sum _ {j=1}^4 \widehat{\alpha} _ j = 1 - (-0.43 - 0.47 - 0.14 - 0.19) = 2.23 \gt 0$ (all companion roots of $1 + 0.43z + 0.47z^2 + 0.14z^3 + 0.19z^4 = 0$ lie strictly outside the unit circle with maximum eigenvalue modulus ${\approx 0.72 \lt 1}$), yielding $\frac{-0.05}{2.23} \approx -0.0224$ ($-0.021$ from unrounded estimates). Note on units: because FRED-QD inflation $\pi _ t$ is quarterly annualized percentage points (or $100\Delta \log P _ t$ quarterly, where $4 \times (-0.022) \times 5 \approx -0.44$ percentage points per year), a permanent ${5}$-percentage-point rise in $U _ t$ shifts $\Delta \pi _ t$ by $5 \times (-0.022) = -0.11$ per quarter (about $-0.44$ percentage points over a four-quarter year).

**Note.** Section 14.43 Illustration. Source passage: Ch_14/Ch_14.md, lines 1972-2033; manuscript p. 494-495.

**Note (references).** (1) Phillips, Alban W. (1958): “The relation between unemployment and the rate of change of money wage rates in the United Kingdom 1861-1957,” *Economica*, 25, 283-299. · [DOI 10.1111/j.1468-0335.1958.tb00003.x](https://doi.org/10.1111/j.1468-0335.1958.tb00003.x)

---

### Example (14.44 Phillips curve and stock price Granger causality tests)

**Depends on:** Example (Section 14.43 Illustration), Definition (14.44 Granger causality), Procedure (14.44 Wald or F test for Granger causality)

**Statement.**
For example, in the results presented in Table 14.3 the F statistic for the hypothesis $\beta _ {1}=\cdots=\beta _ {4}=0$ using the Newey-West covariance matrix is $\mathrm{F}=6.98$ with a p-value of 0.000. This is statistically significant at any conventional level so we can conclude that the unemployment rate has a predictively causal impact on inflation.

Granger causality should not be interpreted structurally outside the context of an economic model. For example consider the regression of GDP growth rates $Y _ {t}$ on stock price growth rates $R _ {t}$. We use the quarterly series from FRED-QD, estimating an AR-DL specification with two lags

$$
    Y _ {t}=\underset{(0.09)}{0.22} Y _ {t-1}+\underset{(0.10)}{0.14} Y _ {t-2}+\underset{(0.01)}{0.03} R _ {t-1}+\underset{(0.01)}{0.01} R _ {t-2} .
$$

The coefficients on the lagged stock price growth rates are small in magnitude but the first lag appears statistically significant. The F statistic for exclusion of $\left(R _ {t-1}, R _ {t-2}\right)$ is $F=9.3$ with a p-value of 0.0002, which is highly significant. We can therefore reject the hypothesis of no Granger causality and deduce that stock prices Granger-cause GDP growth. We should be wary of concluding that this is structurally causal - that stock market movements cause output fluctuations. A more reasonable explanation from economic theory is that stock prices are forward-looking measures of expected future profits. When corporate profits are forecasted to rise the value of corporate stock rises, bidding up stock prices. Thus stock prices move in advance of actual economic activity but are not necessarily structurally causal.

**Note (addendum).** Mathematical completion: Note one subtle specification detail in the stock-price $\mathop{\text{AR-DL}}\nolimits(2, 2)$ display $Y _ t = 0.22 Y _ {t-1} + 0.14 Y _ {t-2} + 0.03 R _ {t-1} + 0.01 R _ {t-2}$: an intercept $\widehat{\alpha} _ 0$ is included in the underlying estimation (omitted from the display for brevity, since quarterly U.S. real GDP growth $Y _ t$ has positive sample mean $\approx 0.65{\char"25}$), and the exclusion test of $(R _ {t-1}, R _ {t-2})$ tests $q = 2$ restrictions ($W = 2F = 18.6$, $ℙ(\chi _ 2^2 \ge 18.6) = e^{-9.3} \approx 0.00009$, matching the reported $F$-distribution $p$-value ${0.0002}$). Formally, forward-looking asset pricing illustrates why predictive measurability $𝔼[Y _ t \mid Y _ {t-1}, \dots, R _ {t-1}, \dots] \ne 𝔼[Y _ t \mid Y _ {t-1}, \dots]$ does not imply structural interventional causality in a potential-outcomes / structural-VAR sense when $R _ {t-1}$ aggregates latent news shocks $\nu _ {t-1}$ about future productivity $Y _ t$.

**Note.** Section 14.44 Granger Causality. Source passage: Ch_14/Ch_14.md, lines 2062-2070; manuscript p. 496.
