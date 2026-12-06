[Econometrics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.2

**Depends on:** Definition 10.1, Theorem 10.1, Theorem 10.20, Result (10.11 moments of the bootstrap mean)

**Regime.** Independent and uniformly integrable observations with the stated mean.

**Delivers.** Bootstrap weak law for the centered mean and convergence to the population mean.

**Statement.**
**Theorem 10.2 Bootstrap WLLN.** If $Y _ {i}$ are independent and uniformly integrable then $\bar{Y}^{\ast}-\bar{Y} \underset{p^{\ast}}{\longrightarrow} 0$ and $\bar{Y}^{\ast} \underset{p^{\ast}}{\longrightarrow} \mu=𝔼[Y]$ as $n \rightarrow \infty$.

**Referenced equations:**

$$
    ℙ[g(X)\gt\epsilon] \leq \epsilon^{-1} 𝔼[g(X)] . \qquad (\text{B.36})
$$

$$
    𝔼^{\ast}\left[\bar{Y}^{\ast}\right]=𝔼^{\ast}\left[\frac{1}{n} \sum _ {i=1}^{n} \mkern0mu Y _ {i}^{\ast}\right]=\frac{1}{n} \sum _ {i=1}^{n} 𝔼^{\ast}\left[Y _ {i}^{\ast}\right]=\frac{1}{n} \sum _ {i=1}^{n} \bar{Y}=\bar{Y} . \qquad (10.12)
$$

$$
    \mathop{\mathrm{var}}\nolimits^{\ast}\left[\bar{Y}^{\ast}\right]=\mathop{\mathrm{var}}\nolimits^{\ast}\left[\frac{1}{n} \sum _ {i=1}^{n} \mkern0mu Y _ {i}^{\ast}\right]=\frac{1}{n^{2}} \sum _ {i=1}^{n} \mathop{\mathrm{var}}\nolimits^{\ast}\left[Y _ {i}^{\ast}\right]=\frac{1}{n^{2}} \sum _ {i=1}^{n} \widehat{\Sigma}=\frac{1}{n} \widehat{\Sigma} \qquad (10.13)
$$

**Proof.**
Fix ${\epsilon\gt0}$. By Markov's inequality (B.36), the facts (10.12) and (10.13), and finally the Marcinkiewicz WLLN (Theorem 10.20) with $r=2$ and $u _ {i}=\left\Vert Y _ {i}\right\Vert$,

$$
    \begin{aligned}
    ℙ^{\ast}\left[\left\Vert\bar{Y}^{\ast}-\bar{Y}\right\Vert\gt\epsilon\right] & \leq \epsilon^{-2} 𝔼^{\ast}\left\Vert\bar{Y}^{\ast}-\bar{Y}\right\Vert^{2} \cr
    & =\epsilon^{-2} \mathop{\mathrm{tr}}\nolimits\left(\mathop{\mathrm{var}}\nolimits^{\ast}\left[\bar{Y}^{\ast}\right]\right) \cr
    & =\epsilon^{-2} \mathop{\mathrm{tr}}\nolimits\left(\frac{1}{n} \widehat{\Sigma}\right) \cr
    & \leq \epsilon^{-2} n^{-2} \sum _ {i=1}^{n} Y _ {i}^{\prime} Y _ {i} \cr
    & \xrightarrow[p]{ } 0.
    \end{aligned}
$$

This establishes that $\bar{Y}^{\ast}-\bar{Y} \xrightarrow[p^{\ast}]{ } 0$.

Since $\bar{Y}-\mu \xrightarrow[p]{ } 0$ by the WLLN, $\bar{Y}-\mu \xrightarrow[p^{\ast}]{ } 0$ by Theorem 10.1. Since $\bar{Y}^{\ast}-\mu=\bar{Y}^{\ast}-\bar{Y}+\bar{Y}-\mu$, we deduce that $\bar{Y}^{\ast}-\mu \underset{p^{\ast}}{\longrightarrow} 0$.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.2`): Two hypotheses and proof steps should be made explicit: (i) for the second conclusion $\bar{Y}^\ast \xrightarrow{p^\ast} \mu$ to hold when $Y _ 1, \dots, Y _ n \in ℝ^m$ are independent (not necessarily identically distributed) and uniformly integrable ($\lim _ {M \to \infty} \sup _ {i \ge 1} 𝔼[\Vert Y _ i\Vert\mathbb{1}\lbrace\Vert Y _ i\Vert \gt M\rbrace] = 0$), one must also assume a common mean $𝔼[Y _ i] = \mu$ (or $\frac{1}{n}\sum _ {i=1}^n 𝔼[Y _ i] \to \mu$); then the i.n.i.d. WLLN (Hansen and Lee (2019, Theorem 1) with $n _ g = 1$) gives $\bar{Y} - \mu \xrightarrow{p} 0$, hence $\bar{Y} - \mu \xrightarrow{p^\ast} 0$ by `Theorem 10.1`, and the conditional union bound $ℙ^\ast(\Vert\bar{Y}^\ast - \mu\Vert \gt \epsilon) \le ℙ^\ast(\Vert\bar{Y}^\ast - \bar{Y}\Vert \gt \epsilon/2) + ℙ^\ast(\Vert\bar{Y} - \mu\Vert \gt \epsilon/2) \xrightarrow{p} 0$ completes the proof; (ii) notice why conditional Chebyshev works in the first step without finite population second moments: conditional on $𝒳 _ n$, $\widehat{\Sigma} = \frac{1}{n}\sum _ {i=1}^n (Y _ i - \bar{Y})(Y _ i - \bar{Y})'$ is finite for every $\omega \in \Omega$ with $\mathop{\mathrm{tr}}\nolimits(\widehat{\Sigma}) = \frac{1}{n}\sum _ {i=1}^n \Vert Y _ i\Vert^2 - \Vert\bar{Y}\Vert^2 \le \frac{1}{n}\sum _ {i=1}^n \Vert Y _ i\Vert^2$, and applying `Theorem 10.20` with $r = 2$ and $u _ i = \Vert Y _ i\Vert$ (which is uniformly integrable) gives $n^{-2}\sum _ {i=1}^n \Vert Y _ i\Vert^2 \xrightarrow{p} 0$. Dropping integrability falsifies both conclusions: for i.i.d. standard Cauchy $Y _ i$, $n^{-1}\max _ {1 \le i \le n}\vert Y _ i\vert$ converges in distribution to a Fréchet law rather than ${0}$, and neither $\bar{Y}^\ast - \bar{Y}$ nor $\bar{Y}^\ast$ concentrates (Athreya (1987)).

**Note.** Section 10.12 Bootstrap Asymptotics. Source passage: Ch_10/Ch_10.md, lines 556-556; proof lines 1661-1675; manuscript p. 272.

**Note (references).** (1) Athreya, Krishna B. (1987): “Bootstrap of the mean in the infinite variance case,” *The Annals of Statistics*, 15, 724-731. · [DOI 10.1214/aos/1176350371](https://doi.org/10.1214/aos/1176350371) (2) Hansen, Bruce E. and Seojeong Lee (2019): “Asymptotic Theory for Clustered Samples,” *Journal of Econometrics*, 210, 268-290. · [DOI 10.1016/j.jeconom.2019.02.001](https://doi.org/10.1016/j.jeconom.2019.02.001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapConvergence.lean#L970-L987)
