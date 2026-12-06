[Econometrics: records](../README.md) / [`ch07`](README.md)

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
