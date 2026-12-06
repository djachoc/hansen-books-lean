[Econometrics: records](../README.md) / [`ch07`](../ch07.md) / part 3 of 5

### Theorem 7.6

**Depends on:** Assumption 7.2, Definition (7.7 HC0 asymptotic covariance estimator), Theorem 7.1, Theorem 7.2, Theorem 7.16

**Regime.** i.i.d. observations, finite fourth moments of Y and X, positive definite regressor moment matrix. Inherited: Assumption 7.2.

**Delivers.** Consistency of the residual score covariance and the HC0 sandwich estimator.

**Statement.**
**Theorem 7.6** Under Assumption 7.2, as $n \rightarrow \infty, \widehat{\Omega}\xrightarrow[p]{} \Omega$ and $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 0} \xrightarrow[p]{} 𝑽 _ {\beta}$.

**Referenced equations:**

$$
    \Omega\lt\infty \qquad (7.6)
$$

$$
    \Vert 𝑨+𝑩\Vert \leq\Vert 𝑨\Vert+\Vert 𝑩\Vert . \qquad (\text{B.16})
$$

$$
    \widehat{e} _ {i}^{2}=e _ {i}^{2}-2 e _ {i} X _ {i}^{\prime}(\widehat{\beta}-\beta)+(\widehat{\beta}-\beta)^{\prime} X _ {i} X _ {i}^{\prime}(\widehat{\beta}-\beta) . \qquad (7.17)
$$

$$
    \left\vert\sum _ {j=1}^{m} x _ {j}\right\vert \leq \sum _ {j=1}^{m}\left\vert x _ {j}\right\vert . \qquad (\text{B.1})
$$

$$
    \left\vert 𝒂^{\prime} 𝒃\right\vert \leq\Vert 𝒂\Vert\Vert 𝒃\Vert . \qquad (\text{B.12})
$$

$$
    𝔼\left\Vert X^{\prime} Y\right\Vert \leq\left(𝔼\Vert X\Vert^{p}\right)^{1 / p}\left(𝔼\Vert Y\Vert^{q}\right)^{1 / q} . \qquad (\text{B.31})
$$

**Proof.**
As shown in Theorem 7.1, $\widehat{𝑸} _ {X X}^{-1} \xrightarrow[p]{ } 𝑸 _ {X X}^{-1}$, so we just need to verify the consistency of $\widehat{\Omega}$. The key is to replace the squared residual $\widehat{e} _ {i}^{2}$ with the squared error $e _ {i}^{2}$, and then show that the difference is asymptotically negligible.

Specifically, observe that

$$
    \begin{aligned}
    \widehat{\Omega} & =\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{e} _ {i}^{2} \cr
    & =\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} e _ {i}^{2}+\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\left(\widehat{e} _ {i}^{2}-e _ {i}^{2}\right) .
    \end{aligned}
$$

The first term is an average of the i.i.d. random variables $X _ {i} X _ {i}^{\prime} e _ {i}^{2}$, and therefore by the WLLN converges in probability to its expectation, namely,

$$
    \frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} e _ {i}^{2} \underset{p}{\longrightarrow} 𝔼\left[X X^{\prime} e^{2}\right]=\Omega .
$$

Technically, this requires that $\Omega$ has finite elements, which was shown in (7.6).

To establish that $\widehat{\Omega}$ is consistent for $\Omega$ it remains to show that

$$
    \frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\left(\widehat{e} _ {i}^{2}-e _ {i}^{2}\right) \underset{p}{\longrightarrow} 0 . \qquad (7.20)
$$

There are multiple ways to do this. A reasonably straightforward yet slightly tedious derivation is to start by applying the triangle inequality (B.16) using a matrix norm:

$$
    \begin{aligned}
    \left\Vert\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\left(\widehat{e} _ {i}^{2}-e _ {i}^{2}\right)\right\Vert & \leq \frac{1}{n} \sum _ {i=1}^{n}\left\Vert X _ {i} X _ {i}^{\prime}\left(\widehat{e} _ {i}^{2}-e _ {i}^{2}\right)\right\Vert \cr
    & =\frac{1}{n} \sum _ {i=1}^{n}\left\Vert X _ {i}\right\Vert^{2}\left\vert\widehat{e} _ {i}^{2}-e _ {i}^{2}\right\vert . \qquad (7.21)
    \end{aligned}
$$

Then recalling the expression for the squared residual (7.17), apply the triangle inequality (B.1) and then the Schwarz inequality (B.12) twice

$$
    \begin{aligned}
    \left\vert\widehat{e} _ {i}^{2}-e _ {i}^{2}\right\vert & \leq 2\left\vert e _ {i} X _ {i}^{\prime}(\widehat{\beta}-\beta)\right\vert+(\widehat{\beta}-\beta)^{\prime} X _ {i} X _ {i}^{\prime}(\widehat{\beta}-\beta) \cr
    & =2\left\vert e _ {i}\right\vert\left\vert X _ {i}^{\prime}(\widehat{\beta}-\beta)\right\vert+\left\vert(\widehat{\beta}-\beta)^{\prime} X _ {i}\right\vert^{2} \cr
    & \leq 2\left\vert e _ {i}\right\vert\left\Vert X _ {i}\right\Vert\Vert\widehat{\beta}-\beta\Vert+\left\Vert X _ {i}\right\Vert^{2}\Vert\widehat{\beta}-\beta\Vert^{2} . \qquad (7.22)
    \end{aligned}
$$

Combining (7.21) and (7.22), we find

$$
    \begin{aligned}
    \left\Vert\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\left(\widehat{e} _ {i}^{2}-e _ {i}^{2}\right)\right\Vert & \leq 2\left(\frac{1}{n} \sum _ {i=1}^{n}\left\Vert X _ {i}\right\Vert^{3}\left\vert e _ {i}\right\vert\right)\Vert\widehat{\beta}-\beta\Vert+\left(\frac{1}{n} \sum _ {i=1}^{n}\left\Vert X _ {i}\right\Vert^{4}\right)\Vert\widehat{\beta}-\beta\Vert^{2} \cr
    & =o _ {p}(1) . \qquad (7.23)
    \end{aligned}
$$

The expression is $o _ {p}(1)$ because $\Vert\widehat{\beta}-\beta\Vert\xrightarrow[p]{} 0$ and both averages in parenthesis are averages of random variables with finite expectation under Assumption 7.2 (and are thus $O _ {p}(1)$ ). Indeed, by Hölder's inequality (B.31)

$$
    𝔼\left[\Vert X\Vert^{3}\vert e\vert\right] \leq\left(𝔼\left[\left(\Vert X\Vert^{3}\right)^{4 / 3}\right]\right)^{3 / 4}\left(𝔼\left[e^{4}\right]\right)^{1 / 4}=\left(𝔼\Vert X\Vert^{4}\right)^{3 / 4}\left(𝔼\left[e^{4}\right]\right)^{1 / 4}\lt\infty .
$$

We have established (7.20) as desired.

We mentioned in Section 7.7 that there are multiple ways to prove the consistency of the covariance matrix estimator $\widehat{\Omega}$. We now show that Theorem 7.16 provides one simple method to establish (7.23) and thus Theorem 7.6. Let $q _ {n}=\max _ {1 \leq i \leq n}\left\vert\widehat{e} _ {i}-e _ {i}\right\vert=o _ {p}\left(n^{-1 / 4}\right)$. Since $\widehat{e} _ {i}^{2}-e _ {i}^{2}=2 e _ {i}\left(\widehat{e} _ {i}-e _ {i}\right)+\left(\widehat{e} _ {i}-e _ {i}\right)^{2}$, then

$$
    \begin{aligned}
    \left\Vert\frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\left(\widehat{e} _ {i}^{2}-e _ {i}^{2}\right)\right\Vert & \leq \frac{1}{n} \sum _ {i=1}^{n}\left\Vert X _ {i} X _ {i}^{\prime}\right\Vert\left\vert\widehat{e} _ {i}^{2}-e _ {i}^{2}\right\vert \cr
    & \leq \frac{2}{n} \sum _ {i=1}^{n}\left\Vert X _ {i}\right\Vert^{2}\left\vert e _ {i}\right\vert\left\vert\widehat{e} _ {i}-e _ {i}\right\vert+\frac{1}{n} \sum _ {i=1}^{n}\left\Vert X _ {i}\right\Vert^{2}\left\vert\widehat{e} _ {i}-e _ {i}\right\vert^{2} \cr
    & \leq \frac{2}{n} \sum _ {i=1}^{n}\left\Vert X _ {i}\right\Vert^{2}\left\vert e _ {i}\right\vert q _ {n}+\frac{1}{n} \sum _ {i=1}^{n}\left\Vert X _ {i}\right\Vert^{2} q _ {n}^{2} \cr
    & \leq o _ {p}\left(n^{-1 / 4}\right) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Three completions make the proof fully self-contained and sharp: (1) *Completion of printed proofs*: In (7.21), $\Vert X _ {i}X _ {i}'(\widehat{e} _ {i}^{2} - e _ {i}^{2})\Vert = \Vert X _ {i}\Vert^{2}\vert\widehat{e} _ {i}^{2} - e _ {i}^{2}\vert$ holds identically in the Frobenius or spectral norm (`Theorem 7.2` completion). In (7.23), `Assumption 7.2` and Hölder's inequality with $(4/3, 4)$ give $𝔼[\Vert X\Vert^{3}\vert e\vert] \le (𝔼\Vert X\Vert^{4})^{3/4}(𝔼[e^{4}])^{1/4} \lt \infty$, so `Theorem 6.1` implies $n^{-1}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{3}\vert e _ {i}\vert \xrightarrow{p} 𝔼[\Vert X\Vert^{3}\vert e\vert]$ and $n^{-1}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{4} \xrightarrow{p} 𝔼\Vert X\Vert^{4}$ (both $O _ {p}(1){}$), and `Result (6.7 stochastic order arithmetic)` gives (7.20) (in Section 7.20's alternative display, read $= o _ {p}(n^{-1/4})$ on the final line using $𝔼[\Vert X\Vert^{2}\vert e\vert] \le (𝔼\Vert X\Vert^{4})^{1/2}(𝔼[e^{2}])^{1/2} \lt \infty$ and $q _ {n} = o _ {p}(n^{-1/4})$ from `Theorem 7.16`). Combining $\widehat{𝑸} _ {XX}^{-1} \xrightarrow{p} 𝑸 _ {XX}^{-1}$ (`Theorem 7.1`) and $\widehat{\Omega} \xrightarrow{p} \Omega$ via `Theorem 6.6` on $(𝑨, 𝑩) \mapsto 𝑨𝑩𝑨$ delivers $\widehat{𝑽} _ {\beta}^{\mathrm{HC0}} \xrightarrow{p} 𝑸 _ {XX}^{-1}\Omega 𝑸 _ {XX}^{-1} = 𝑽 _ {\beta}$ (White (1980, Theorem 1)). (2) *Sharper minimal-moment proof without fourth moments*: Under i.i.d. sampling with only $𝔼\Vert X\Vert^{2} \lt \infty$, $𝑸 _ {XX} \gt 0$, $𝔼[X e] = 0$, and $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$, `Theorem 6.1` still gives $\widetilde{\Omega} _ {0} := n^{-1}\sum _ {i=1}^{n} X _ {i}X _ {i}'e _ {i}^{2} \xrightarrow{p} \Omega$ and $n^{-1}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{2}e _ {i}^{2} = O _ {p}(1)$, while `Theorem 6.15` applied to the uniformly integrable i.i.d. sequence $\lbrace\Vert X _ {i}\Vert^{2}\rbrace \subset L^{1}(ℙ)$ gives $n^{-1}\max _ {1 \le i \le n}\Vert X _ {i}\Vert^{2} \xrightarrow{p} 0$; setting $\Delta _ {i} := X _ {i}'(\widehat{\beta} - \beta)$ and using $\sqrt{n}(\widehat{\beta} - \beta) = O _ {p}(1)$ gives $R _ {n} := n^{-1}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{2}\Delta _ {i}^{2} \le (n^{-1}\max _ {i \le n}\Vert X _ {i}\Vert^{2})(n^{-1}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{2})\Vert\sqrt{n}(\widehat{\beta} - \beta)\Vert^{2} = o _ {p}(1)$, and Cauchy–Schwarz yields $\Vert\widehat{\Omega} - \widetilde{\Omega} _ {0}\Vert _ {F} \le 2(n^{-1}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{2}e _ {i}^{2})^{1/2}R _ {n}^{1/2} + R _ {n} = o _ {p}(1)$. (3) *Clustered-sample extension*: Under `Assumption 4.4`, Arellano's cluster-robust estimator $\widehat{\Omega} _ {\mathrm{CR}} = n^{-1}\sum _ {g=1}^{G}𝑿 _ {g}'\widehat{𝒆} _ {g}\widehat{𝒆} _ {g}'𝑿 _ {g}$ satisfies self-normalized consistency $\Omega _ {n}^{-1/2}\widehat{\Omega} _ {\mathrm{CR}}\Omega _ {n}^{-1/2} \xrightarrow{p} 𝑰 _ {k}$ and $𝑽 _ {n}^{-1/2}\widehat{𝑽} _ {\mathrm{CR}}𝑽 _ {n}^{-1/2} \xrightarrow{p} 𝑰 _ {k}$ under $(\sum _ {g=1}^{G} n _ {g}^{r})^{2/r}/n \le C \lt \infty$, $\max _ {1 \le g \le G} n _ {g}^{2}/n \to 0$, and uniformly bounded ${2}s$-th moments (`Hansen and Lee (2019, Theorem 3)` and `Hansen and Lee (2019, Theorem 9)`); by contrast, if $G$ is fixed while $n _ {g} \to \infty$ (violating $\max _ {g \le G} n _ {g}^{2}/n \to 0$), $\widehat{\Omega} _ {\mathrm{CR}}$ is inconsistent and converges in distribution to a random Wishart-type limit (Ibragimov and Müller (2010); Bester, Conley, and Hansen (2011); for multiway clustering see Cameron, Gelbach, and Miller (2011)).

**Note.** Section 7.7 bounds the residual substitution by sample moments and the OLS estimation error. Section 7.20 gives the book’s alternative bound using uniform residual consistency. Section 7.7 Heteroskedastic Covariance Matrix Estimation. Source passage: Ch_07/Ch_07.md, lines 515-515; proof lines 454-513, 1295-1304; manuscript p. 173.

**Note (references).** (1) Bester, C. Alan, Timothy G. Conley, and Christian B. Hansen (2011): “Inference with dependent data using cluster covariance estimators,” *Journal of Econometrics*, 165, 137-151. · [DOI 10.1016/j.jeconom.2011.01.007](https://doi.org/10.1016/j.jeconom.2011.01.007) (2) Cameron, A. C., Gelbach, J. B., and Miller, D. L. (2011). "Robust Inference With Multiway Clustering." Journal of Business & Economic Statistics, 29(2), 238–249. · [DOI 10.1198/jbes.2010.07136](https://doi.org/10.1198/jbes.2010.07136) (3) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001) (4) Ibragimov, Rustam and Ulrich K. Müller (2010): “t-statistic based correlation and heterogeneity robust inference,” *Journal of Business and Economic Statistics*, 28, 453-468. · [DOI 10.1198/jbes.2009.08046](https://doi.org/10.1198/jbes.2009.08046) (5) White, Halbert (1980): “A heteroskedasticity-consistent covariance matrix estimator and a direct test for heteroskedasticity,” *Econometrica*, 48, 817-838. · [DOI 10.2307/1912934](https://doi.org/10.2307/1912934)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L1865-L2004)

---

### Definition (7.8 exact and asymptotic covariance notation)

**Depends on:** Definition (7.7 HC0 asymptotic covariance estimator), Definition (7.6 homoskedastic plug-in covariance estimator)

**Statement.**
The exact variance of $\widehat{\beta}$ (under the assumptions of the linear regression model) and the asymptotic variance of $\sqrt{n}(\widehat{\beta}-\beta)$ (under the more general assumptions of the linear projection model) are

$$
    \begin{aligned}
    𝑽 _ {\widehat{\beta}} & =\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑫 𝑿\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    𝑽 _ {\beta} & =\mathop{\mathrm{avar}}\nolimits[\sqrt{n}(\widehat{\beta}-\beta)]=𝑸 _ {X X}^{-1} \Omega 𝑸 _ {X X}^{-1} .
    \end{aligned}
$$

The HC0 estimators of these two covariance matrices are

$$
    \begin{aligned}
    & \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 0}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \mkern0mu \widehat{e} _ {i}^{2}\right)\left(𝑿^{\prime} 𝑿\right)^{-1} \cr
    & \widehat{𝑽} _ {\beta}^{\mathrm{HC} 0}=\widehat{𝑸} _ {X X}^{-1} \widehat{\Omega} \widehat{𝑸} _ {X X}^{-1}
    \end{aligned}
$$

and satisfy the simple relationship $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 0}=n \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 0}$.

Similarly, under the assumption of homoskedasticity the exact and asymptotic variances simplify to

$$
    \begin{aligned}
    𝑽 _ {\widehat{\beta}}^{0} & =\left(𝑿^{\prime} 𝑿\right)^{-1} \sigma^{2} \cr
    𝑽 _ {\beta}^{0} & =𝑸 _ {X X}^{-1} \sigma^{2} .
    \end{aligned}
$$

Their standard estimators are

$$
    \begin{aligned}
    & \widehat{𝑽} _ {\widehat{\beta}}^{0}=\left(𝑿^{\prime} 𝑿\right)^{-1} s^{2} \cr
    & \widehat{𝑽} _ {\beta}^{0}=\widehat{𝑸} _ {X X}^{-1} s^{2}
    \end{aligned}
$$

which also satisfy the relationship $\widehat{𝑽} _ {\beta}^{0}=n \widehat{𝑽} _ {\widehat{\beta}}^{0}$.

**Note (addendum).** Mathematical completion: Structurally, $𝑽 _ {\widehat{\beta}}$ and $𝑽 _ {\widehat{\beta}}^{0}$ are $\sigma(𝑿)$-measurable random $k \times k$ matrices defined on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$ under the linear CEF regression model ($𝔼[𝒆 \mid 𝑿] = 0$ a.s., plus $𝔼[𝒆𝒆' \mid 𝑿] = \sigma^{2}𝑰 _ {n}$ for $𝑽 _ {\widehat{\beta}}^{0}$), whereas $𝑽 _ {\beta}$ and $𝑽 _ {\beta}^{0}$ are deterministic population matrices defined in the broader linear projection model ($𝔼[X e] = 0$); on $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k\rbrace$ (with $n \gt k$ for $s^{2}$), the exact scaling identities $\widehat{𝑽} _ {\beta}^{\mathrm{HC0}} = n\widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC0}}$ and $\widehat{𝑽} _ {\beta}^{0} = n\widehat{𝑽} _ {\widehat{\beta}}^{0}$ hold algebraically via $\widehat{𝑸} _ {XX} = n^{-1}𝑿'𝑿$.

**Note.** The chapter distinguishes the covariance of the estimator from the covariance after square-root-n scaling. Section 7.8 Summary of Covariance Matrix Notation. Source passage: Ch_07/Ch_07.md, lines 523-561; manuscript p. 173.

---

### Definition (7.9 scaled HC1 HC2 and HC3 estimators)

**Depends on:** Definition (7.7 HC0 asymptotic covariance estimator)

**Statement.**
To do so we introduce their scaled versions, e.g. $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 1}=n \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 1}, \widehat{𝑽} _ {\beta}^{\mathrm{HC} 2}=n \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 2}$, and $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 3}=n \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3}$. These are (alternative) estimators of the asymptotic covariance matrix $𝑽 _ {\beta}$.

The alternative estimators $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 2}$ and $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 3}$ take the form (7.19) but with $\widehat{\Omega}$ replaced by

$$
    \widetilde{\Omega}=\frac{1}{n} \sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-2} X _ {i} X _ {i}^{\prime} \widehat{e} _ {i}^{2}
$$

and

$$
    \bar{\Omega}=\frac{1}{n} \sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-1} X _ {i} X _ {i}^{\prime} \widehat{e} _ {i}^{2},
$$

respectively.

**Referenced equations:**

$$
    \widehat{𝑽} _ {\beta}^{\mathrm{HC} 0}=\widehat{𝑸} _ {X X}^{-1} \widehat{\Omega} \widehat{𝑸} _ {X X}^{-1} . \qquad (7.19)
$$

**Note (printed slip).** The text says that V̂\_β^HC2 and V̂\_β^HC3 take the form (7.19) with Ω̂ replaced by Ω̃, which has weights (1 − h_ii)⁻², and by Ω̄, which has weights (1 − h_ii)⁻¹, 'respectively'. The order is reversed. By (4.38) and (4.39) in Section 4.14, HC2 uses the weights (1 − h_ii)⁻¹, so it corresponds to Ω̄, and HC3 uses the weights (1 − h_ii)⁻², so it corresponds to Ω̃.

**Note (addendum).** Mathematical completion: Finite-sample well-posedness requires $n \gt k$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ for $\widehat{𝑽} _ {\beta}^{\mathrm{HC1}} = \frac{n}{n-k}\widehat{𝑽} _ {\beta}^{\mathrm{HC0}}$, and additionally $\max _ {1 \le i \le n} h _ {ii} \lt 1$ for $\bar{\Omega}$ (HC2, Horn, Horn, and Duncan (1975)) and $\widetilde{\Omega}$ (HC3, MacKinnon and White (1985)): even when $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ and $n \gt k$, an observation can have $h _ {i i} = 1$ (e.g., a singleton dummy $D _ {j} = \mathbb{1}\lbrace j = i\rbrace$, which forces $\widehat{e} _ {i} = 0$ and leaves $(1 - h _ {ii})^{-1}\widehat{e} _ {i}^{2} = 0/0$ undefined), though $ℙ(\max _ {1 \le i \le n} h _ {ii} \lt 1) \to 1$ under `Assumption 7.1` by `Theorem 7.17`. On $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k,\thinspace \max _ {1 \le i \le n} h _ {ii} \lt 1\rbrace$, $0 \le h _ {ii} \lt 1$ implies $1 \le (1 - h _ {ii})^{-1} \le (1 - h _ {ii})^{-2}$ and hence the exact Loewner ordering $0 \le \widehat{𝑽} _ {\beta}^{\mathrm{HC0}} \le \widehat{𝑽} _ {\beta}^{\mathrm{HC2}} \le \widehat{𝑽} _ {\beta}^{\mathrm{HC3}}$.

**Note.** Section 4.14 gives the underlying finite-sample estimators. Leverage values are the diagonal elements of the projection matrix, recalled in Section 7.21. Section 7.9 Alternative Covariance Matrix Estimators. Source passage: Ch_07/Ch_07.md, lines 569-569, 579-591; manuscript p. 173-174.

**Note (references).** (1) Horn, S. D., R. A. Horn, and D. B. Duncan. (1975): “Estimating heteroscedastic variances in linear model,” *Journal of the American Statistical Association*, 70, 380-385. · [DOI 10.1080/01621459.1975.10479877](https://doi.org/10.1080/01621459.1975.10479877) (2) MacKinnon, James G. and Halbert White (1985): “Some heteroskedasticity-consistent covariance matrix estimators with improved finite sample properties,” *Journal of Econometrics*, 29, 305-325. · [DOI 10.1016/0304-4076(85)90158-7](https://doi.org/10.1016/0304-4076%2885%2990158-7)

---

### Theorem 7.7

**Depends on:** Assumption 7.2, Definition (7.9 scaled HC1 HC2 and HC3 estimators), Theorem 7.6, Theorem 7.17

**Regime.** i.i.d. observations, finite fourth moments of Y and X, positive definite regressor moment matrix. Inherited: Assumption 7.2.

**Delivers.** Consistency of both adjusted score covariance estimators and the HC1, HC2 and HC3 covariance estimators.

**Statement.**
**Theorem 7.7** Under Assumption 7.2, as $n \rightarrow \infty, \widetilde{\Omega} \underset{p}{\longrightarrow} \Omega, \bar{\Omega} \underset{p}{\longrightarrow} \Omega, \widehat{𝑽} _ {\beta}^{\mathrm{HC1}} \xrightarrow[p]{ }$ $𝑽 _ {\beta}, \widehat{𝑽} _ {\beta}^{\mathrm{HC} 2} \underset{p}{\longrightarrow} 𝑽 _ {\beta}$, and $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 3} \xrightarrow[p]{ } 𝑽 _ {\beta}$.

**Referenced equations:**

$$
    \widehat{𝑽} _ {\beta}^{\mathrm{HC} 0}=\widehat{𝑸} _ {X X}^{-1} \widehat{\Omega} \widehat{𝑸} _ {X X}^{-1} . \qquad (7.19)
$$

$$
    \Vert 𝑨+𝑩\Vert \leq\Vert 𝑨\Vert+\Vert 𝑩\Vert . \qquad (\text{B.16})
$$

**Proof.**
First, consider $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 1}$. Notice that $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 1}=n \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 1}=\frac{n}{n-k} \widehat{𝑽} _ {\beta}^{\mathrm{HC} 0}$ where $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 0}$ was defined in (7.19) and shown consistent for $𝑽 _ {\beta}$ in Theorem 7.6. If $k$ is fixed as $n \rightarrow \infty$, then $\frac{n}{n-k} \rightarrow 1$ and thus

$$
    \widehat{𝑽} _ {\beta}^{\mathrm{HC} 1}=(1+o(1)) \widehat{𝑽} _ {\beta}^{\mathrm{HC} 0} \underset{p}{\longrightarrow} 𝑽 _ {\beta} .
$$

Thus $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 1}$ is consistent for $𝑽 _ {\beta}$.

To show that these estimators also consistent for $𝑽 _ {\beta}$ given $\widehat{\Omega} \xrightarrow[p]{} \Omega$ it is sufficient to show that the differences $\widetilde{\Omega}-\widehat{\Omega}$ and $\bar{\Omega}-\widehat{\Omega}$ converge in probability to zero as $n \rightarrow \infty$.

The trick is the fact that the leverage values are asymptotically negligible:

$$
    h _ {n}^{\ast}=\max _ {1 \leq i \leq n} h _ {i i}=o _ {p}(1) . \qquad (7.24)
$$

(See Theorem 7.17 in Section 7.21.) Then using the triangle inequality (B.16)

$$
    \begin{aligned}
    \Vert\bar{\Omega}-\widehat{\Omega}\Vert & \leq \frac{1}{n} \sum _ {i=1}^{n}\left\Vert X _ {i} X _ {i}^{\prime}\right\Vert \widehat{e} _ {i}^{2}\left\vert\left(1-h _ {i i}\right)^{-1}-1\right\vert \cr
    & \leq\left(\frac{1}{n} \sum _ {i=1}^{n}\left\Vert X _ {i}\right\Vert^{2} \widehat{e} _ {i}^{2}\right)\left\vert\left(1-h _ {n}^{\ast}\right)^{-1}-1\right\vert .
    \end{aligned}
$$

The sum in parenthesis can be shown to be $O _ {p}(1)$ under Assumption 7.2 by the same argument as in in the proof of Theorem 7.6. (In fact, it can be shown to converge in probability to $𝔼\left[\Vert X\Vert^{2} e^{2}\right]$.) The term in absolute values is $o _ {p}(1)$ by (7.24). Thus the product is $o _ {p}(1)$ which means that $\bar{\Omega}=\widehat{\Omega}+o _ {p}(1) \xrightarrow[p]{ } \Omega$.

Similarly,

$$
    \begin{aligned}
    \Vert\widetilde{\Omega}-\widehat{\Omega}\Vert & \leq \frac{1}{n} \sum _ {i=1}^{n}\left\Vert X _ {i} X _ {i}^{\prime}\right\Vert \hat{e} _ {i}^{2}\left\vert\left(1-h _ {i i}\right)^{-2}-1\right\vert \cr
    & \leq\left(\frac{1}{n} \sum _ {i=1}^{n}\left\Vert X _ {i}\right\Vert^{2} \widehat{e} _ {i}^{2}\right)\left\vert\left(1-h _ {n}^{\ast}\right)^{-2}-1\right\vert \cr
    & =o _ {p}(1) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Complete verification of each step: (1) *W.p.a. 1 leverage guard and monotonicity*: Under `Assumption 7.2` (in fact under `Assumption 7.1` alone, $r = 2$), `Theorem 7.1` and `Theorem 7.17` give $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) \to 1$ and $h _ {n}^{\ast} := \max _ {1 \le i \le n} h _ {ii} = o _ {p}(1)$ ($o _ {p}(n^{-1/2})$ at $r = 4$), so $A _ {n} := \lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k,\thinspace h _ {n}^{\ast} \le 1/2\rbrace$ satisfies $ℙ(A _ {n}) \to 1$. On $A _ {n}$, every $h _ {ii} \in [0, h _ {n}^{\ast}] \subseteq [0, 1/2]$, and strict monotonicity of $u \mapsto (1 - u)^{-m} - 1$ ($m \in \lbrace1, 2\rbrace$) on $[0, 1/2]$ gives $0 \le (1 - h _ {ii})^{-m} - 1 \le (1 - h _ {n}^{\ast})^{-m} - 1$ without division by zero, while `Theorem 6.6` gives $(1 - h _ {n}^{\ast})^{-m} - 1 \xrightarrow{p} 0$. (2) *Proof of parenthetical limit*: By cyclic trace (`Theorem A.1`), $n^{-1}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{2}\widehat{e} _ {i}^{2} = \mathop{\mathrm{tr}}\nolimits(\widehat{\Omega})$; since $\mathop{\mathrm{tr}}\nolimits$ is linear and continuous, `Theorem 7.6` and `Theorem 6.6` immediately yield $n^{-1}\sum _ {i=1}^{n}\Vert X _ {i}\Vert^{2}\widehat{e} _ {i}^{2} = \mathop{\mathrm{tr}}\nolimits(\widehat{\Omega}) \xrightarrow{p} \mathop{\mathrm{tr}}\nolimits(\Omega) = 𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$ (hence $O _ {p}(1){}$), proving $\bar{\Omega} - \widehat{\Omega} \xrightarrow{p} 0$ and $\widetilde{\Omega} - \widehat{\Omega} \xrightarrow{p} 0$, and sandwiching with $\widehat{𝑸} _ {XX}^{-1} \xrightarrow{p} 𝑸 _ {XX}^{-1}$ via `Theorem 6.6` yields consistency of $\widehat{𝑽} _ {\beta}^{\mathrm{HC2}}$ and $\widehat{𝑽} _ {\beta}^{\mathrm{HC3}}$ (remarkably, the minimal i.i.d. conditions $𝔼\Vert X\Vert^{2} \lt \infty$, $𝑸 _ {XX} \gt 0$, $𝔼[X e] = 0$, and $𝔼[\Vert X\Vert^{2}e^{2}] \lt \infty$ already suffice for all of HC0–HC3). Asymptotic negligibility $h _ {n}^{\ast} = o _ {p}(1)$ and $k/n \to 0$ are essential: when $k _ {n}/n \to \gamma \in (0, 1)$, HC0–HC3 diverge to distinct limits and can be inconsistent (Cattaneo, Jansson, and Newey (2018)).

**Note.** Section 7.9 first handles the HC1 scale factor, then bounds the HC2 and HC3 adjustments by the largest leverage. The powers and accent conventions for the two adjusted score covariance estimates are printed immediately before (7.24). Section 7.9 Alternative Covariance Matrix Estimators. Source passage: Ch_07/Ch_07.md, lines 621-621; proof lines 571-577, 592-619; manuscript p. 174.

**Note (references).** (1) Cattaneo, Matias D., Michael Jansson, and Whitney K. Newey (2018): “Inference in linear regression models with many covariates and heteroscedasticity,” *Journal of the American Statistical Association*, 113, 1350-1361. · [DOI 10.1080/01621459.2017.1328360](https://doi.org/10.1080/01621459.2017.1328360)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/ConsistencyAndCLT.lean#L2229-L2481)

---

### Definition (7.10 plug-in parameter transformation)

**Depends on:** Definition (7.1 linear projection coefficient)

**Statement.**
In most serious applications a researcher is actually interested in a specific transformation of the coefficient vector $\beta=\left(\beta _ {1}, \ldots, \beta _ {k}\right)$. For example, the researcher may be interested in a single coefficient $\beta _ {j}$ or a ratio $\beta _ {j} / \beta _ {l}$. More generally, interest may focus on a quantity such as consumer surplus which could be a complicated function of the coefficients. In any of these cases we can write the parameter of interest $\theta$ as a function of the coefficients, e.g. $\theta=r(\beta)$ for some function $r: ℝ^{k} \rightarrow ℝ^{q}$. The estimate of $\theta$ is

$$
    \widehat{\theta}=r(\widehat{\beta}) .
$$

**Note (addendum).** Mathematical completion: In nonlinear econometric applications such as coefficient ratios $\theta = \beta _ {j}/\beta _ {\ell}$ ($\beta _ {\ell} \ne 0$), $r$ is naturally defined only on an open subset $U \subseteq ℝ^{k}$ containing the true $\beta$ rather than all of $ℝ^{k}$. Extending $r : U \to ℝ^{q}$ Borel-measurably to $ℝ^{k} \to ℝ^{q}$ (for example by `Mathlib`'s division-by-zero convention $x/0 = 0$) makes $\widehat{\theta} = r(\widehat{\beta})$ a globally defined Borel-measurable random vector for every $n \ge 1$, while $ℙ(\widehat{\beta} \in U) \to 1$ whenever $\beta \in U$ ($U$ open) and $\widehat{\beta} \xrightarrow{p} \beta$.

**Note.** Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 629-633; manuscript p. 175.

---

### Theorem 7.8

**Depends on:** Assumption 7.1, Definition (7.10 plug-in parameter transformation), Theorem 7.1, Theorem 6.6

**Regime.** i.i.d., finite second moments, positive definite regressor moment matrix and continuity at the true coefficient. Inherited: Assumption 7.1.

**Delivers.** Consistency of the plug-in transformation.

**Statement.**
**Theorem 7.8** Under Assumption 7.1, if $r(\beta)$ is continuous at the true value of $\beta$ then as $n \rightarrow \infty, \widehat{\theta} \xrightarrow[p]{ } \theta$.

**Proof.**
By the continuous mapping theorem (Theorem 6.6) and the fact $\widehat{\beta} \xrightarrow[p]{ } \beta$ we can deduce that $\widehat{\theta}$ is consistent for $\theta$ if the function $r(\cdot)$ is continuous.

**Note (addendum).** Mathematical completion: Assume $r : ℝ^{k} \to ℝ^{q}$ (or a Borel-measurable extension of $r : U \to ℝ^{q}$ from an open neighborhood $U \ni \beta$) is $(ℬ(ℝ^{k}), ℬ(ℝ^{q}))$-measurable and continuous at the true $\beta$ (continuity at the single point $\beta$ without Borel measurability away from $\beta$ does not ensure measurability of $r(\widehat{\beta})$, `Theorem 6.6` completion). Since `Theorem 7.1` gives $\widehat{\beta} \xrightarrow{p} \beta$ under `Assumption 7.1`, `Theorem 6.6` (`hansen_2022_probabilitystatistics :: Theorem 7.7`) yields $\widehat{\theta} = r(\widehat{\beta}) \xrightarrow{p} r(\beta) = \theta$. Continuity at $\beta$ cannot be dropped: under `Assumption 7.2` with $V _ {11} \gt 0$ and $\beta _ {1} = 0$, the threshold indicator $r(b) = \mathbb{1}\lbrace b _ {1} \gt 0\rbrace$ gives $\widehat{\theta} = \mathbb{1}\lbrace\sqrt{n}\widehat{\beta} _ {1} \gt 0\rbrace \xrightarrow{d} \mathrm{Bernoulli}(1/2) \overset{p\rule[-0.5ex]{0pt}{0pt}}{\nrightarrow} 0 = r(0)$.

**Note.** The preceding sentence applies continuous mapping to the consistent coefficient estimator. Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 637-637; proof lines 635-635; manuscript p. 175.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L173-L183)

---

### Assumption 7.3

**Depends on:** Definition (7.10 plug-in parameter transformation)

**Statement.**
**Assumption 7.3** $r(\beta): ℝ^{k} \rightarrow ℝ^{q}$ is continuously differentiable at the true value of $\beta$ and $𝑹=\frac{\partial}{\partial \beta} r(\beta)^{\prime}$ has rank $q$.

**Note (addendum).** Mathematical completion: Because $𝑹 = (\nabla r _ {1}(\beta), \dots, \nabla r _ {q}(\beta)) \in ℝ^{k \times q}$ (whose transpose $𝑹' = Dr(\beta) \in ℝ^{q \times k}$ is the Jacobian matrix with $(j, \ell)$ entry $\partial r _ {j}(\beta)/\partial\beta _ {\ell}$) satisfies $\mathop{\mathrm{rank}}\nolimits(𝑹) \le \min(k, q)$, requiring $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ forces $q \le k$ (while $q \ge 1$ is a standing convention, since for $q = 0$ the rank condition holds trivially). Formally, "continuously differentiable at the true value of $\beta$" means $r$ is differentiable on an open neighborhood $U \subseteq ℝ^{k}$ of $\beta$ and $b \mapsto Dr(b)$ is continuous at $\beta$: total Fréchet differentiability at $\beta$ alone already suffices for the Delta Method in `Theorem 7.9` (van der Vaart (1998, Theorem 3.1)), continuity of $D r$ at $\beta$ is needed for plug-in Jacobian consistency $\widehat{𝑹} \xrightarrow{p} 𝑹$ in `Theorem 7.10`, and full column rank $\mathop{\mathrm{rank}}\nolimits(𝑹) = q$ is needed only when inverting $𝑽 _ {\theta} = 𝑹'𝑽 _ {\beta}𝑹$ in `Assumption 7.4`, `Theorem 7.11`, `Theorem 7.13`, and `Theorem 7.14`.

**Note.** The derivative matrix R has k rows and q columns. Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 641-641; manuscript p. 175.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L133-L141)

---

### Theorem 7.9

**Depends on:** Assumption 7.2, Assumption 7.3, Definition (7.10 plug-in parameter transformation), Theorem 7.3, Theorem 6.8

**Regime.** i.i.d., finite fourth moments, positive definite regressor moment matrix and continuously differentiable transformation with full-rank derivative. Inherited: Assumptions 7.2 and 7.3.

**Delivers.** Asymptotic multivariate normality of the transformed estimator with covariance R′VβR.

**Statement.**
**Theorem 7.9 Asymptotic Distribution of Functions of Parameters**

Under Assumptions 7.2 and 7.3, as $n \rightarrow \infty$,

$$
    \sqrt{n}(\widehat{\theta}-\theta) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽 _ {\theta}\right) \qquad (7.25)
$$

where $𝑽 _ {\theta}=𝑹^{\prime} 𝑽 _ {\beta} 𝑹$.

**Proof.**
Furthermore, if the transformation is sufficiently smooth, by the Delta Method (Theorem 6.8) we can show that $\widehat{\theta}$ is asymptotically normal.

**Note (addendum).** Mathematical completion: Complete Delta-Method derivation (`Theorem 6.8`; `hansen_2022_probabilitystatistics :: Theorem 8.8`; van der Vaart (1998, Theorem 3.1)): Under `Assumption 7.2`, `Theorem 7.3` gives $W _ {n} := \sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} W \sim \mathrm{N}(0, 𝑽 _ {\beta})$, whence $\widehat{\beta} - \beta = n^{-1/2}W _ {n} \xrightarrow{p} 0$ and $ℙ(\widehat{\beta} \in U) \to 1$ on the open neighborhood $U \ni \beta$ where $r$ is differentiable with $D r$ continuous at $\beta$ (`Assumption 7.3`). By the coordinatewise Mean Value Theorem, $r$ is Fréchet differentiable at $\beta$: defining $h : ℝ^{k} \to ℝ^{q}$ by $h(0) = 0$, $h(u) = \Vert u\Vert^{-1}(r(\beta + u) - r(\beta) - 𝑹'u)$ for $u \in (U - \beta) \setminus \lbrace0\rbrace$, and $h(u) = 0$ otherwise, $h$ is Borel measurable and continuous at ${0}$, so `Theorem 6.6` gives $h(\widehat{\beta} - \beta) \xrightarrow{p} 0$. On $\lbrace\widehat{\beta} \in U\rbrace$ (probability ${1} - o(1){}$), $\sqrt{n}(\widehat{\theta} - \theta) = 𝑹'W _ {n} + \Vert W _ {n}\Vert\thinspace h(\widehat{\beta} - \beta)$; since $\Vert W _ {n}\Vert = O _ {p}(1)$ and $h(\widehat{\beta} - \beta) = o _ {p}(1)$, Slutsky's theorem, `Theorem 6.7`, and `Theorem 5.2` yield $\sqrt{n}(\widehat{\theta} - \theta) \xrightarrow{d} 𝑹'W \sim \mathrm{N}(0, 𝑹'𝑽 _ {\beta}𝑹)$. Differentiability at $\beta$ is essential: for $r(b) = \vert b _ {1}\vert$ at $\beta _ {1} = 0$ ($V _ {11} \gt 0$), $\sqrt{n}(\widehat{\theta} - \theta) = \vert\sqrt{n}\widehat{\beta} _ {1}\vert \xrightarrow{d} \vert\mathrm{N}(0, V _ {11})\vert$ is folded normal rather than Gaussian.

**Note.** Section 7.10 invokes the delta method immediately before the smoothness assumption and the theorem. Section 7.10 Functions of Parameters. Source passage: Ch_07/Ch_07.md, lines 643-651; proof lines 639-639; manuscript p. 175.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch07/DeltaWaldAndLeverage.lean#L269-L294)

---

[Previous part](part_02.md) · [Next part](part_04.md)
