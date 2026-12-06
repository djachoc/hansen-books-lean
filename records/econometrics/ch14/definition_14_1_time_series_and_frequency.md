[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.1 time series and frequency)

**Depends on:** none

**Statement.**
A **time series** $Y _ {t} \in ℝ^{m}$ is a process which is sequentially ordered over time. In this textbook we focus on discrete time series where $t$ is an integer, though there is also a considerable literature on continuous-time processes. To denote the time period it is typical to use the subscript $t$. The time series is **univariate** if $m=1$ and **multivariate** if $m\gt1$. This chapter is primarily focused on univariate time series models, though we describe the concepts for the multivariate case when the added generality does not add extra complication.

Most economic time series are recorded at discrete intervals such as annual, quarterly, monthly, weekly, or daily. The number of observaed periods $s$ per year is called the **frequency**. In most cases we will denote the observed sample by the periods $t=1, \ldots, n$.

Because of the sequential nature of time series we expect that observations close in calender time, e.g. $Y _ {t}$ and its **lagged** value $Y _ {t-1}$, will be dependent. This type of dependence structure requires a different distributional theory than for cross-sectional and clustered observations since we cannot divide the sample into independent groups. Many of the issues which distinguish time series from cross-section econometrics concern the modeling of these dependence relationships.

**Note (addendum).** Mathematical completion: In Lean 4 / `Mathlib` probability theory, an observed scalar or vector time series $(Y _ 1, \dots, Y _ n)$ is formalized as the finite-coordinate restriction $t \in \lbrace1, \dots, n\rbrace$ of a doubly-infinite measurable stochastic process $(Y _ t) _ {t \in ℤ}$ (or one-sided $(Y _ t) _ {t \in ℕ _ 0}$ when initial conditions at $t = 0$ are fixed) defined on a common underlying probability space $(\Omega, ℱ, ℙ)$ taking values in $(ℝ^m, ℬ(ℝ^m))$, where $t$ indexes equally spaced sampling intervals of fixed calendar length ${\Delta \tau \gt 0}$ (e.g., $\Delta \tau = 1/4$ year for quarterly data and $\Delta \tau = 1/12$ year for monthly data). Embedding finite samples into a doubly-infinite index set $ℤ$ is required so lag operators $Y _ {t-k}$ ($k \ge 1$) and shift-invariance definitions of stationarity (`Definition 14.1`, `Definition 14.2`) are well-defined for all $t$ without boundary truncation.

**Note.** Section 14.1 Introduction. Source passage: Ch_14/Ch_14.md, lines 7-11; manuscript p. 444.
