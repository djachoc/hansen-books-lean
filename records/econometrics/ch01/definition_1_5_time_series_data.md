[Econometrics: records](../README.md) / [`ch01`](README.md)

### Definition (1.5 time series data)

**Depends on:** none

**Statement.**
Time series data are indexed by time. Typical examples include macroeconomic aggregates, prices, and interest rates. This type of data is characterized by serial dependence. Most aggregate economic data is only available at a low frequency (annual, quarterly, or monthly) so the sample size is typically much smaller than in cross-section studies. An exception is financial data where data are available at a high frequency (daily, hourly, or by transaction) so sample sizes can be quite large.

**Note (addendum).** Mathematical completion: Formally, a discrete-time stochastic process is an indexed family $\lbrace W _ {t} : t \in 𝕋\rbrace$ of $(ℱ, ℬ(ℝ^{d}))$-measurable random vectors on $(\Omega, ℱ, ℙ)$ over a totally ordered time index set $𝕋 \subseteq ℤ$ (or a strictly increasing timestamp sequence $0 \le \tau _ {1} \lt \dots \lt \tau _ {T}$ in transaction-level financial data), observed on a finite sample window $t \in \lbrace1, \dots, T\rbrace$ ($T \ge 1$) and adapted to its natural filtration $ℱ _ {t} := \sigma(W _ {s} : s \le t)$. Because serial dependence violates product-measure factorization across $t$, laws of large numbers and central limit theorems as $T \to \infty$ require temporal stability and memory-decay conditions such as strict or covariance stationarity combined with ergodicity, strong ($\alpha$-) mixing, or martingale-difference structure (Brockwell and Davis (1991); Davidson (1994, Chapter 14)). Moreover, high-frequency financial asymptotics must distinguish increasing-span limits ($T\Delta \to \infty$ at sampling interval ${\Delta \gt 0}$, required to identify stationary means and drift parameters) from fixed-span infill limits (${\Delta \to 0}$ with $T\Delta = \overline{\tau}$ fixed, which identify integrated volatility of continuous-time semimartingales but cannot consistently estimate drift).

**Note.** Section 1.5 Standard Data Structures. Source passage: Ch_01/Ch_01.md, lines 83-83; manuscript p. 4.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
