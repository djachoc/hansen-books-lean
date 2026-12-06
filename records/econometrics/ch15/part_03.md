[Econometrics: records](../README.md) / [`ch15`](../ch15.md) / part 3 of 4

### Definition (15.12 Akaike information criterion for VAR lag selection)

**Depends on:** Definition (15.9 VAR least squares estimator)

**Statement.**
For a data-dependent rule to pick the lag length $p$ it is recommended to minimize an information criterion. The formula for the AIC is

$$
    \begin{aligned}
    \mathop{\mathrm{AIC}}\nolimits(p) & =n \mathop{\mathrm{logdet}}\nolimits \widehat{\Sigma}(p)+2 K(p) \cr
    \widehat{\Sigma}(p) & =\frac{1}{n} \sum _ {t=1}^{n} \widehat{e} _ {t}(p) \widehat{e} _ {t}(p)^{\prime} \cr
    K(p) & =m(p m+1)
    \end{aligned}
$$

where $K(p)$ is the number of parameters and $\widehat{e} _ {t}(p)$ is the OLS residual vector from the model with $p$ lags. The log determinant is the criterion from the multivariate normal likelihood.

In Stata the AIC for a set of estimated VAR models can be compared using the `varsoc` command. It should be noted, however, that the Stata routine actually displays $\mathop{\mathrm{AIC}}\nolimits(p) / n=\mathop{\mathrm{logdet}}\nolimits \widehat{\Sigma}(p)+2 K(p) / n$. This does not affect the ranking of the models but makes the differences between models appear misleadingly small.

**Referenced equations:**

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {t=1}^{n} \widehat{e} _ {t} \widehat{e} _ {t}^{\prime} . \qquad (15.8)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $\mathop{\mathrm{AIC}}\nolimits(p) = n\mathop{\mathrm{logdet}}\nolimits\widehat{\Sigma}(p) + 2m(pm + 1)$ across candidate orders $p \in \lbrace0, 1, \dots, \bar{p}\rbrace$ requires two conditions (Lütkepohl (2005, Section 4.3)): (i) **common estimation sample**: given raw observations $Y _ 1, \dots, Y _ N$, all candidate models $0 \le p \le \bar{p}$ must be estimated on the identical effective sample $t = \bar{p} + 1, \dots, N$ of length $n = N - \bar{p}$ (comparing $\mathop{\mathrm{AIC}}\nolimits(p)$ computed on varying sample sizes $N - p$ invalidates likelihood comparison); and (ii) **strict positive definiteness** $\widehat{\Sigma}(p) \gt 0$ ($\det\widehat{\Sigma}(p) \gt 0$, requiring $n \ge m(\bar{p} + 1) + 1$). Under conditional Gaussianity $e _ t \mid ℱ _ {t-1} \sim \mathrm{N}(0, \Sigma)$, the conditional log-likelihood is $\ell _ n(𝑨, \Sigma) = -\frac{nm}{2}\log(2\pi) - \frac{n}{2}\mathop{\mathrm{logdet}}\nolimits\Sigma - \frac{1}{2}\sum _ {t=1}^n (Y _ t - 𝑨^{\prime}X _ t)^{\prime}\Sigma^{-1}(Y _ t - 𝑨^{\prime}X _ t)$; profiling at $(\widehat{𝑨}(p), \widehat{\Sigma}(p))$ gives $\sum _ {t=1}^n \widehat{e} _ t(p)^{\prime}\widehat{\Sigma}(p)^{-1}\widehat{e} _ t(p) = n\mathop{\mathrm{tr}}\nolimits(\widehat{\Sigma}(p)^{-1}\widehat{\Sigma}(p)) = nm$, so $-2\ell _ n(\widehat{𝑨}(p), \widehat{\Sigma}(p)) = nm(1 + \log(2\pi)) + n\mathop{\mathrm{logdet}}\nolimits\widehat{\Sigma}(p)$, dropping the additive constant $nm(1 + \log(2\pi))$ and adding ${2}K(p)$ (excluding the $m(m+1)/2$ covariance parameters, which are constant across $p$). Asymptotically, for a true $\mathop{\mathrm{VAR}}\nolimits(p _ 0)$ with $p _ 0 \le \bar{p}$, AIC satisfies $\lim _ {n \to \infty}ℙ[\widehat{p} _ {\mathrm{AIC}} \lt p _ 0] = 0$ but $\lim _ {n \to \infty}ℙ[\widehat{p} _ {\mathrm{AIC}} \gt p _ 0] \gt 0$ (Lütkepohl (2005, Corollary 4.3.1)), whereas BIC/SC ($n\mathop{\mathrm{logdet}}\nolimits\widehat{\Sigma}(p) + K(p)\log n$) and Hannan-Quinn ($n\mathop{\mathrm{logdet}}\nolimits\widehat{\Sigma}(p) + 2K(p)\log\log n$) achieve weak consistency $\widehat{p} \xrightarrow{p} p _ 0$ (Lütkepohl (2005, Corollary 4.2.2)).

**Note.** Section 15.12 Selection of Lag Length in an VAR. Source passage: Ch_15/Ch_15.md, lines 449-461; manuscript p. 521.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

---

### Definition (15.14 h-step predictive VAR)

**Depends on:** Definition (15.2 vector autoregressive model)

**Statement.**
In some contexts (including prediction) it is useful to consider models where the dependent variable is dated multiple periods ahead of the right-hand-side variables. These equations can be single equation or multivariate; we can consider both as special cases of a VAR (as a single equation model can be written as one equation taken from a VAR system). An $h$-step predictive VAR(p) takes the form

$$
    Y _ {t+h}=b _ {0}+𝑩 _ {1} Y _ {t}+\cdots+𝑩 _ {p} Y _ {t-p+1}+u _ {t} . \qquad (15.12)
$$

The integer $h \geq 1$ is the **horizon**. A one-step predictive VAR equals a standard VAR. The coefficients should be viewed as the best linear predictors of $Y _ {t+h}$ given $\left(Y _ {t}, \ldots, Y _ {t-p+1}\right)$.

**Note (addendum).** Mathematical completion: Well-posedness of the best linear predictor coefficients $(b _ 0, 𝑩 _ 1, \dots, 𝑩 _ p)$ in (15.12) requires covariance stationarity (or strict stationarity with $𝔼\Vert Y _ t\Vert^2 \lt \infty$) and strict positive definiteness of the $(mp + 1) \times (mp + 1)$ regressor second-moment matrix $𝑸 = 𝔼[X _ {t,\mathrm{pred}}X _ {t,\mathrm{pred}}^{\prime}] \gt 0$ for $X _ {t,\mathrm{pred}} := (1, Y _ t^{\prime}, \dots, Y _ {t-p+1}^{\prime})^{\prime}$ (which equals $𝔼[X _ {t+1}X _ {t+1}^{\prime}] \gt 0$ under `Theorem 15.8` whenever ${0 \lt \Sigma \lt \infty}$), defining $𝑩 := [b _ 0, 𝑩 _ 1, \dots, 𝑩 _ p]^{\prime} = 𝑸^{-1}𝔼[X _ {t,\mathrm{pred}}Y _ {t+h}^{\prime}]$ with $𝔼[X _ {t,\mathrm{pred}}u _ t^{\prime}] = 𝟎$. When the true process is not a $\mathop{\mathrm{VAR}}\nolimits(p)$, $b _ 0 + \sum _ {j=1}^p 𝑩 _ j Y _ {t+1-j}$ is the finite-lag linear projection $𝒫[Y _ {t+h} \mid 1, Y _ t, \dots, Y _ {t-p+1}]$, which generally differs from the full-history projection $𝒫 _ t[Y _ {t+h}]$, and $u _ t$ need not truncate at lag $h - 1$.

**Note.** Section 15.14 Predictive Regressions. Source passage: Ch_15/Ch_15.md, lines 471-477; manuscript p. 522.

---

### Theorem 15.12

**Depends on:** Definition (15.5 impulse response function), Result (15.5 impulse response equals Wold coefficient), Definition (15.7 p-th order vector autoregression and characteristic roots), Definition (15.14 h-step predictive VAR)

**Regime.** stationary VAR(p) process Y_t and forecast horizon h >= 1

**Delivers.** h-step linear predictive representation as a predictive VAR(p) with MA(h-1) error u_t and leading coefficient matrix B_1 = Theta_h = IRF(h)

**Statement.**
**Theorem 15.12** If $Y _ {t}$ is a VAR(p) process then its $h$-step predictive regression is a predictive VAR(p) with $u _ {t}$ a MA(h-1) process and $𝑩 _ {1}=\Theta _ {h}=\mathop{\mathrm{IRF}}\nolimits(h)$.

**Referenced equations:**

$$
    Y _ {t+h}=b _ {0}+𝑩 _ {1} Y _ {t}+\cdots+𝑩 _ {p} Y _ {t-p+1}+u _ {t} . \qquad (15.12)
$$

**Proof.**
The first part of the theorem is established by back-substitution. Since $Y _ {t}$ is a VAR(p) process,

$$
    Y _ {t+h}=a _ {0}+𝑨 _ {1} Y _ {t+h-1}+𝑨 _ {2} Y _ {t+h-2}+\cdots+𝑨 _ {p} Y _ {t+h-p}+e _ {t} .
$$

We then substitute out the first lag. We find

$$
    \begin{aligned}
    Y _ {t+h} & =a _ {0}+𝑨 _ {1}\left(a _ {0}+𝑨 _ {1} Y _ {t+h-2}+𝑨 _ {2} Y _ {t+h-3}+\cdots+𝑨 _ {p} Y _ {t+h-p-1}+e _ {t-1}\right)+𝑨 _ {2} Y _ {t+h-2}+\cdots+𝑨 _ {p} Y _ {t+h-p}+e _ {t} \cr
    & =a _ {0}+𝑨 _ {1} a _ {0}+\left(𝑨 _ {1} 𝑨 _ {1}+𝑨 _ {2}\right) Y _ {t+h-2}+\left(𝑨 _ {1} 𝑨 _ {2}+𝑨 _ {3}\right) Y _ {t+h-3}+\cdots+𝑨 _ {p} 𝑨 _ {p} Y _ {t+h-p-1}+𝑨 _ {1} e _ {t-1}+e _ {t} .
    \end{aligned}
$$

We continue making substitutions. With each substitution the error increases its MA order. After $h-1$ substitutions the equation takes the form (15.12) with $u _ {t}$ an MA(h-1) process.

To recognize that $𝑩 _ {1}=\Theta _ {h}$, notice that the deduction that $u _ {t}$ is an MA(h-1) process means that we can equivalently write (15.12) as

$$
    Y _ {t+h}=b _ {0}+\sum _ {j=1}^{\infty} 𝑩 _ {j} Y _ {t+1-j}+u _ {t}
$$

with $𝑩 _ {j}=0$ for $j\gt p$. That is, the equation (15.12) includes all relevant lags. By the projection properties of regression coefficients this means that the coefficient $𝑩 _ {1}$ is invariant to replacing the regressor $Y _ {t}$ by the innovation from its regression on the other lags. This is the VAR(p) model itself which has innovation $e _ {t}$. We have deduced that the coefficient $𝑩 _ {1}$ is equivalent to that in the regression

$$
    Y _ {t+h}=b _ {0}+𝑩 _ {1} e _ {t}+\sum _ {j=2}^{\infty} 𝑩 _ {j} Y _ {t+1-j}+u _ {t} .
$$

Notice that $e _ {t}$ is uncorrelated with the other regressors. Thus $𝑩 _ {1}=\frac{\partial}{\partial e _ {t}^{\prime}} 𝒫 _ {t}\left[Y _ {t+h}\right]=\Theta _ {h}$ as claimed. This completes the proof.

**Note (printed slip).** In the proof, the back-substitution displays for $Y _ {t+h}$ print innovation subscripts $e _ t$ and $e _ {t-1}$ instead of $e _ {t+h}$ and $e _ {t+h-1}$, and the expanded display prints $𝑨 _ p 𝑨 _ p Y _ {t+h-p-1}$ instead of $𝑨 _ 1 𝑨 _ p Y _ {t+h-p-1}$.

**Note (addendum).** Mathematical completion: Assume explicitly that $(Y _ t) _ {t \in ℤ}$ is a causal covariance-stationary $\mathop{\mathrm{VAR}}\nolimits(p)$ process (`Theorem 15.7`: all roots of $\det 𝑨(z) = 0$ satisfy $\vert r\vert \gt 1$, with white noise $e _ t$ from `Definition 15.1` satisfying ${\Sigma \gt 0}$ so $𝑸 \gt 0$ by `Theorem 15.8` and the projection coefficients in (15.12) are uniquely identified). *Complete companion-matrix proof* (resolving the back-substitution slips for all $h \ge 1$; cf. Lütkepohl (2005, Section 3.5.2) and Plagborg-Møller and Wolf (2021, Proposition 1)): In the companion representation $\widetilde{Y} _ s = \widetilde{a} _ 0 + 𝑭\widetilde{Y} _ {s-1} + \widetilde{e} _ s$ of `Theorem 15.7` ($\widetilde{Y} _ t = (Y _ t^{\prime}, Y _ {t-1}^{\prime}, \dots, Y _ {t-p+1}^{\prime})^{\prime}$, $𝑱 = [𝑰 _ m, 𝟎 _ {m \times m(p-1)}]$, $\widetilde{a} _ 0 = 𝑱^{\prime}a _ 0$, $\widetilde{e} _ s = 𝑱^{\prime}e _ s$), iterating $h \ge 1$ steps forward from period $t$ gives $\widetilde{Y} _ {t+h} = \sum _ {k=0}^{h-1} 𝑭^k \widetilde{a} _ 0 + 𝑭^h \widetilde{Y} _ t + \sum _ {k=0}^{h-1} 𝑭^k \widetilde{e} _ {t+h-k}$. Pre-multiplying by $𝑱$ and recalling $\Theta _ k = 𝑱𝑭^k𝑱^{\prime}$ yields $Y _ {t+h} = b _ 0 + \sum _ {j=1}^p 𝑩 _ j Y _ {t+1-j} + u _ t$, where $b _ 0 := \sum _ {k=0}^{h-1} \Theta _ k a _ 0$, $[𝑩 _ 1, \dots, 𝑩 _ p] := 𝑱𝑭^h \in ℝ^{m \times mp}$, and $u _ t := \sum _ {k=0}^{h-1} \Theta _ k e _ {t+h-k}$. First, since $Y _ {t+1-j} = \mu + \sum _ {r=0}^{\infty} \Theta _ r e _ {t+1-j-r}$ ($1 \le j \le p$) lies in $ℳ _ t = \overline{\mathop{\mathrm{span}}\nolimits}(\lbrace1\rbrace \cup \lbrace e _ s : s \le t\rbrace)$ while $u _ t \in \mathop{\mathrm{span}}\nolimits\lbrace e _ {t+1}, \dots, e _ {t+h}\rbrace \perp ℳ _ t$ (`Theorem 15.1`), we have $𝔼[u _ t] = 0$ and $𝔼[u _ t Y _ {t+1-j}^{\prime}] = 𝟎$ for all $j = 1, \dots, p$, proving that $b _ 0 + \sum _ {j=1}^p 𝑩 _ j Y _ {t+1-j}$ is the exact best linear predictor (15.12) (uniquely identified since $𝑸 \gt 0$). Second, $u _ t = \sum _ {k=0}^{h-1} \Theta _ k e _ {t+h-k}$ is a vector $\mathop{\mathrm{MA}}\nolimits(h - 1)$ process (`Theorem 15.1` gives $𝔼[u _ t u _ {t-\ell}^{\prime}] = 𝟎$ for $\vert\ell\vert \ge h$). Third, post-multiplying $[𝑩 _ 1, \dots, 𝑩 _ p] = 𝑱𝑭^h$ by $𝑱^{\prime}$ immediately extracts the first $m \times m$ block $𝑩 _ 1 = (𝑱𝑭^h)𝑱^{\prime} = \Theta _ h = \mathop{\mathrm{IRF}}\nolimits(h)$ (`Result (15.5 impulse response equals Wold coefficient)`). Notice also why the text's FWL argument extends the sum to $j \ge p + 1$ with $𝑩 _ j = 𝟎$: equation (15.12) contains only $p - 1$ lags $(Y _ {t-1}, \dots, Y _ {t-p+1})$ beyond $Y _ t$, so residualizing $Y _ t$ on those $p - 1$ lags alone would *not* yield $e _ t$; appending $Y _ {t-p}$ with true zero coefficient $𝑩 _ {p+1} = 𝟎$ leaves $𝑩 _ 1$ unchanged in population while making the residual of $Y _ t$ on $(1, Y _ {t-1}, \dots, Y _ {t-p})$ equal to $e _ t$.

**Note.** Section 15.14 Predictive Regressions. Source passage: Ch_15/Ch_15.md, lines 481-481; proof lines 1254-1283; manuscript p. 522.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (2) Plagborg-Møller, Mikkel and Christian K. Wolf (2021): “Local projections and VARs estimate the same impulse responses,” *Econometrica*, 89, 955-980. · [DOI 10.3982/ecta17813](https://doi.org/10.3982/ecta17813)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch15/VARForecast.lean#L129-L170)

---

### Definition (15.14 least squares predictive VAR estimator)

**Depends on:** Definition (15.11 VAR covariance matrix estimators), Definition (15.14 h-step predictive VAR)

**Statement.**
The predictive regression (15.12) can be estimated by least squares. We can write the estimates as

$$
    Y _ {t+h}=\widehat{b} _ {0}+\widehat{𝑩} _ {1} Y _ {t}+\cdots+\widehat{𝑩} _ {p} Y _ {t-p+1}+\widehat{u} _ {t} . \qquad (15.13)
$$

For a distribution theory we need to apply Theorem 15.11 since the innovations $u _ {t}$ are a moving average and thus violate the MDS assumption. It follows as well that the covariance matrix for the estimators should be estimated by the Newey-West (15.11) estimator. There is a difference, however. Since $u _ {t}$ is known to be a MA(h-1) a reasonable choice is to set $M=h-1$ and use the simple weights $w _ {\ell}=1$. Indeed, this was the original suggestion by L. Hansen and Hodrick (1980).

For a distributional theory we can apply Theorem 15.11. Let $b$ be the vector of coefficients in (15.12) and $\widehat{b}$ the corresponding least squares estimator. Let $X _ {t}$ be the vector of regressors in (15.12).

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{a}} & =\left(𝑰 _ {n} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right) \widehat{\Omega} _ {M}\left(𝑰 _ {n} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right) \cr
    \widehat{\Omega} _ {M} & =\sum _ {\ell=-M}^{M} w _ {\ell} \sum _ {1 \leq t-\ell \leq n}\left(\widehat{e} _ {t-\ell} \otimes X _ {t-\ell}\right)\left(\widehat{e} _ {t}^{\prime} \otimes X _ {t}^{\prime}\right) \cr
    w _ {\ell} & =1-\frac{\vert\ell\vert}{M+1} .
    \end{aligned}
    \qquad (15.11)
$$

$$
    Y _ {t+h}=b _ {0}+𝑩 _ {1} Y _ {t}+\cdots+𝑩 _ {p} Y _ {t-p+1}+u _ {t} . \qquad (15.12)
$$

**Note (addendum).** Mathematical completion: Given $N$ raw observations $(Y _ 1, \dots, Y _ N)$, estimating (15.13) at horizon $h \ge 1$ and lag order $p \ge 1$ uses $n = N - p - h + 1$ effective pairs $(Y _ {t+h}, X _ t)$ with $X _ t = (1, Y _ t^{\prime}, \dots, Y _ {t-p+1}^{\prime})^{\prime}$ ($p \le t \le N - h$), requiring $\sum _ {t=p}^{N-h} X _ t X _ t^{\prime} \gt 0$ ($n \ge mp + 1$). Regarding covariance estimation, the unweighted Hansen-Hodrick choice ($w _ {\ell} = 1$ for $\vert\ell\vert \le h - 1$) mentioned in the text is consistent when $Y _ t$ is a correctly specified $\mathop{\mathrm{VAR}}\nolimits(p)$ with MDS innovations $e _ t$ (so $u _ t \otimes X _ t$ has zero autocovariance for $\vert\ell\vert \ge h$), but is *not* guaranteed positive semidefinite in finite samples for $h \ge 2$ and can produce negative variance estimates; using Bartlett weights $w _ {\ell} = 1 - \vert\ell\vert/(M + 1)$ with $M \ge h - 1$ guarantees $\widehat{\Omega} _ M \ge 0$ (`Definition (15.11 VAR covariance matrix estimators)`), or alternatively, augmenting (15.13) with one extra lag $Y _ {t-p}$ (Montiel Olea and Plagborg-Møller (2021, Proposition 1)) makes the residualized score for $\widehat{𝑩} _ 1$ serially uncorrelated under MDS innovations, allowing heteroskedasticity-robust inference without HAC truncation.

**Note.** Section 15.14 Predictive Regressions. Source passage: Ch_15/Ch_15.md, lines 487-495; manuscript p. 522.

**Note (references).** (1) Hansen, Lars Peter and Robert J. Hodrick (1980): “Forward exchange rates as optimal predictors of future spot rates: An econometric analysis,” *Journal of Political Economy*, 88, 829-853. · [DOI 10.1086/260910](https://doi.org/10.1086/260910) (2) Montiel Olea, José Luis and Mikkel Plagborg-Møller (2021): “Local projection inference is simpler and more robust than you think,” *Econometrica*, 89, 1789-1823. · [DOI 10.3982/ecta18756](https://doi.org/10.3982/ecta18756)

---

### Theorem 15.13

**Depends on:** Theorem 15.11, Definition (15.14 h-step predictive VAR), Definition (15.14 least squares predictive VAR estimator)

**Regime.** strictly stationary and ergodic Y_t with Sigma > 0, E&#124;&#124;Y_t&#124;&#124;^r < infty for some r > 4, and mixing coefficients satisfying sum\_{l=1}^infty alpha(l)^{1-4/r} < infty

**Delivers.** asymptotic normality sqrt(n)(b_hat - b) ->\_d N(0, V) for the h-step predictive regression estimator with long-run sandwich covariance V = (I_m otimes Q^{-1}) Omega (I_m otimes Q^{-1})

**Statement.**
**Theorem 15.13** If $Y _ {t}$ is strictly stationary, ergodic, ${\Sigma\gt0}$, and for some $r\gt4$, $𝔼\left\Vert Y _ {t}\right\Vert^{r}\lt\infty$ and the mixing coefficients satisfy $\sum _ {\ell=1}^{\infty} \alpha(\ell)^{1-4 / r}\lt\infty$, then as $n \rightarrow$ $\infty, \sqrt{n}(\hat{b}-b) \xrightarrow[d]{ } \mathrm{N}(0, 𝑽)$ where

$$
    \begin{aligned}
    & 𝑽=\left(𝑰 _ {m} \otimes 𝑸^{-1}\right) \Omega\left(𝑰 _ {m} \otimes 𝑸^{-1}\right) \cr
    & 𝑸=𝔼\left[X _ {t} X _ {t}^{\prime}\right] \cr
    & \Omega=\sum _ {\ell=-\infty}^{\infty} 𝔼\left[\left(\widehat{u} _ {t-\ell} \otimes X _ {t-\ell}\right)\left(\widehat{u} _ {t}^{\prime} \otimes X _ {t}^{\prime}\right)\right] .
    \end{aligned}
$$

**Referenced equations:**

$$
    Y _ {t+h}=b _ {0}+𝑩 _ {1} Y _ {t}+\cdots+𝑩 _ {p} Y _ {t-p+1}+u _ {t} . \qquad (15.12)
$$

$$
    Y _ {t+h}=\widehat{b} _ {0}+\widehat{𝑩} _ {1} Y _ {t}+\cdots+\widehat{𝑩} _ {p} Y _ {t-p+1}+\widehat{u} _ {t} . \qquad (15.13)
$$

**Proof.** Not proved in source. Preceding the statement, the book says: "For a distributional theory we can apply Theorem 15.11."

**Note (printed slip).** In the display for the population matrix $\Omega$, the summand prints least squares residuals $\widehat{u} _ {t-\ell}$ and $\widehat{u} _ t^{\prime}$; read population projection errors $u _ {t-\ell}$ and $u _ t^{\prime}$.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 15.13): Here $X _ t := (1, Y _ t^{\prime}, \dots, Y _ {t-p+1}^{\prime})^{\prime} \in ℝ^{mp+1}$ ($h \ge 1, p \ge 1$), $𝑩 := [b _ 0, 𝑩 _ 1, \dots, 𝑩 _ p]^{\prime} = 𝑸^{-1}𝔼[X _ t Y _ {t+h}^{\prime}]$, $b := \mathop{\mathrm{vec}}\nolimits(𝑩)$, and $u _ t := Y _ {t+h} - 𝑩^{\prime}X _ t$ is the population projection error satisfying $𝔼[X _ t u _ t^{\prime}] = 𝟎$ (correcting $\widehat{u}$ to $u$ in $\Omega$, per the printed-slip note). *Proof*: Since $r \gt 4$, $𝔼\Vert Y _ t\Vert _ 2^2 \le (𝔼\Vert Y _ t\Vert _ 2^r)^{2/r} \lt \infty$. By strict stationarity, $𝑸 = 𝔼[X _ t X _ t^{\prime}] = 𝔼[X _ {t-1,\mathrm{VAR}}X _ {t-1,\mathrm{VAR}}^{\prime}]$, so ${\Sigma \gt 0}$ implies $𝑸 \gt 0$ by `Theorem 15.8` (with $\Sigma$ finite by $𝔼\Vert Y _ t\Vert _ 2^2 \lt \infty$). Define $v _ t := u _ t \otimes X _ t = \mathop{\mathrm{vec}}\nolimits(X _ t u _ t^{\prime}) \in ℝ^{m(mp+1)}$, so $𝔼[v _ t] = 𝟎$. By `Result (Minkowski's Inequality B.34)` and Cauchy-Schwarz, $𝔼\Vert X _ t\Vert _ 2^r \lt \infty$, $𝔼\Vert u _ t\Vert _ 2^r \lt \infty$, and $𝔼\Vert v _ t\Vert _ 2^{r/2} \le (𝔼\Vert u _ t\Vert _ 2^r 𝔼\Vert X _ t\Vert _ 2^r)^{1/2} \lt \infty$ with $s := r/2 \gt 2$. Because $v _ t$ is a fixed Borel-measurable function of the $(h + p)$-period window $(Y _ {t+h}, Y _ {t+h-1}, \dots, Y _ {t-p+1})$, $(v _ t) _ {t \in ℤ}$ is strictly stationary and ergodic (`Theorem 14.5`) with strong mixing coefficients satisfying $\alpha _ v(\ell) \le \alpha(\ell - h - p + 1)$ for all $\ell \ge h + p$ (`Theorem 14.12`), whence $\sum _ {\ell=0}^{\infty} \alpha _ v(\ell)^{1 - 2/s} \le (h + p) + \sum _ {k=1}^{\infty} \alpha(k)^{1 - 4/r} \lt \infty$. Applying `Theorem 14.15` (with exponent $s = r/2 \gt 2$ and `hansen_2022_probabilitystatistics :: Theorem 8.4`) gives absolute convergence of $\Omega = \sum _ {\ell=-\infty}^{\infty} 𝔼[v _ {t-\ell}v _ t^{\prime}] = \sum _ {\ell=-\infty}^{\infty} 𝔼[(u _ {t-\ell} \otimes X _ {t-\ell})(u _ t^{\prime} \otimes X _ t^{\prime})]$ and $\frac{1}{\sqrt{n}}\sum _ {t=1}^n v _ t \xrightarrow{d} \mathrm{N}(0, \Omega)$. Meanwhile $\widehat{𝑸} := \frac{1}{n}\sum _ {t=1}^n X _ t X _ t^{\prime} \xrightarrow{p} 𝑸 \gt 0$ (`Theorem 14.9`), so $(𝑰 _ m \otimes \widehat{𝑸}^{-1}) \xrightarrow{p} (𝑰 _ m \otimes 𝑸^{-1})$ (`Theorem 6.6`), and Slutsky's theorem (`Theorem 6.7`) yields $\sqrt{n}(\widehat{b} - b) = (𝑰 _ m \otimes \widehat{𝑸}^{-1})(\frac{1}{\sqrt{n}}\sum _ {t=1}^n v _ t) \xrightarrow{d} \mathrm{N}(0, (𝑰 _ m \otimes 𝑸^{-1})\Omega(𝑰 _ m \otimes 𝑸^{-1}))$. When $Y _ t$ is a true $\mathop{\mathrm{VAR}}\nolimits(p)$ with MDS innovations $𝔼[e _ t \mid ℱ _ {t-1}] = 0$, $u _ t = \sum _ {k=0}^{h-1} \Theta _ k e _ {t+h-k}$ satisfies $𝔼[u _ t \mid ℱ _ t] = 0$, so for every $\ell \ge h$, $(u _ {t-\ell}, X _ {t-\ell}, X _ t)$ is $ℱ _ t$-measurable and $𝔼[v _ {t-\ell}v _ t^{\prime}] = 𝟎$, truncating $\Omega$ to $\vert\ell\vert \le h - 1$.

**Note.** Section 15.14 Predictive Regressions. Source passage: Ch_15/Ch_15.md, lines 520-528; manuscript p. 524.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch15/VARMixingLimits.lean#L330-L402). Also: [`theorem_15_13`](../../../lean/Hansen_METRICS/Ch15/VARMixingLimits.lean#L249-L326)

---

### Definition (15.15 plug-in VAR impulse response estimator)

**Depends on:** Definition (15.5 impulse response function), Definition (15.9 VAR least squares estimator)

**Statement.**
Within a VAR(p) model the impulse responses are determined by the VAR coefficients. We can write this mapping as $\Theta _ {h}=g _ {h}(𝑨)$. The plug-in approach suggests the estimator $\widehat{\Theta} _ {h}=g _ {h}(\widehat{𝑨})$ given the VAR(p) coefficient estimator $\widehat{𝑨}$. These are the impulse responses implied by the estimated VAR coefficients. While it is possible to explicitly write the function $g _ {h}(𝑨)$, a computationally simple approach is to use Theorem 15.5 which shows that the impulse response matrices can be written as a simple recursion in the VAR coefficients. Thus the impulse response estimator satisfies the recursion

$$
    \widehat{\Theta} _ {h}=\sum _ {\ell=1}^{\min [h, p]} \widehat{𝑨} _ {\ell} \widehat{\Theta} _ {h-\ell} .
$$

We then set $\widehat{\mathop{\mathrm{IRF}}\nolimits}(h)=\widehat{\Theta} _ {h}$.

**Note (addendum).** Mathematical completion: Initialized at $\widehat{\Theta} _ 0 = 𝑰 _ m$, the recursion $\widehat{\Theta} _ h = \sum _ {\ell=1}^{\min(h,p)} \widehat{𝑨} _ {\ell}\widehat{\Theta} _ {h-\ell}$ is equivalently the closed-form polynomial map $\widehat{\Theta} _ h = g _ h(\widehat{𝑨}) = 𝑱\widehat{𝑭}^h𝑱^{\prime} \in C^{\infty}(ℝ^{(mp+1) \times m}; ℝ^{m \times m})$ of the estimated companion matrix $\widehat{𝑭}$ (`Theorem 15.7`), which depends only on the slope block $\boldsymbol{\alpha} := \mathop{\mathrm{vec}}\nolimits([𝑨 _ 1, \dots, 𝑨 _ p]) \in ℝ^{m^2 p}$ and not on $a _ 0$. Differentiating $\Theta _ h = 𝑱𝑭^h𝑱^{\prime}$ via the matrix product rule $\mathrm{d}(𝑭^h) = \sum _ {k=0}^{h-1} 𝑭^k(\mathrm{d}𝑭)𝑭^{h-1-k}$ and $\mathrm{d}𝑭 = 𝑱^{\prime}\mathrm{d}[𝑨 _ 1, \dots, 𝑨 _ p]$ yields the exact analytical Jacobian $𝑮 _ h := \frac{\partial \mathop{\mathrm{vec}}\nolimits(\Theta _ h)}{\partial \boldsymbol{\alpha}^{\prime}} = \sum _ {k=0}^{h-1} 𝑱(𝑭^{\prime})^{h-1-k} \otimes \Theta _ k \in ℝ^{m^2 \times m^2 p}$ (Lütkepohl (2005, Proposition 3.6)), so under `Theorem 15.10` or `Theorem 15.11` the Delta method (`Theorem 6.8`) gives $\sqrt{n}\thinspace\mathop{\mathrm{vec}}\nolimits(\widehat{\Theta} _ h - \Theta _ h) \xrightarrow{d} \mathrm{N}(0, 𝑮 _ h 𝑽 _ {\boldsymbol{\alpha}}𝑮 _ h^{\prime})$. **Critical rank-degeneracy caveat**: for $h \ge 2$, $𝑮 _ h$ can lose row rank on lower-dimensional parameter subsets—most notably at $𝑨 _ 1 = \dots = 𝑨 _ p = 𝟎$, where $\Theta _ k = 𝟎$ for $k \ge 1$ and $𝑱(𝑭^{\prime})^{h-1} = 𝟎$ only for $h \gt p$ (so for every $h \ge 2$ only when $p = 1$; for $2 \le h \le p$, $𝑱(𝑭^{\prime})^{h-1}$ selects the $h$-th lag block, so $𝑮 _ h = 𝑱(𝑭^{\prime})^{h-1} \otimes 𝑰 _ m \ne 𝟎$ has full row rank and the Delta method remains non-degenerate at this point), making $𝑮 _ h = 𝟎$ for $h \gt p$ so $\sqrt{n}(\widehat{\Theta} _ h - \Theta _ h) \xrightarrow{p} 𝟎$, $n\widehat{\Theta} _ h$ has a non-Gaussian quadratic limit for $p \lt h \le 2p$ (for larger $h$ the leading term of $\Theta _ h$ at $𝑨 = 𝟎$ is a product of $\lceil h/p \rceil \ge 3$ coefficient blocks, so the nondegenerate scaling is $n^{\lceil h/p \rceil/2}$), and both Delta-method and standard bootstrap confidence intervals fail (Benkwitz, Lütkepohl, and Neumann (2000, Theorem 3.1), Lütkepohl (2005, Section 3.7.1)). In persistent stationary VARs, finite-sample OLS bias also biases $\widehat{\Theta} _ h$ toward zero, motivating Kilian (1998, Section III)'s stationarity-adjusted bootstrap-after-bootstrap procedure.

**Note.** Initialized at $\widehat{\Theta} _ 0 = 𝑰 _ m$. Asymptotic standard errors follow by the delta method, though recursive bootstrap confidence intervals are more widely used because $\widehat{\mathop{\mathrm{IRF}}\nolimits}(h)$ is highly nonlinear in $\widehat{𝑨}$; Stata's `irf` command (`irf create`, `irf graph irf`, `irf graph cirf`) computes unscaled responses with homoskedastic delta-method or normal-approximation bootstrap intervals. Section 15.15 Impulse Response Estimation. Source passage: Ch_15/Ch_15.md, lines 534-540; manuscript p. 524.

**Note (references).** (1) Benkwitz, Alexander, Helmut Lütkepohl, and Michael H. Neumann (2000): “Problems related to confidence intervals for impulse responses of autoregressive processes,” *Econometric Reviews*, 19, 69-103. · [DOI 10.1080/07474930008800460](https://doi.org/10.1080/07474930008800460) (2) Kilian, L. (1998). "Small-sample confidence intervals for impulse response functions." The Review of Economics and Statistics 80(2), 218–230. · [DOI 10.1162/003465398557465](https://doi.org/10.1162/003465398557465) (3) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)

---

### Definition (15.16 local projection impulse response estimator)

**Depends on:** Definition (15.5 impulse response function), Definition (15.14 h-step predictive VAR), Definition (15.14 least squares predictive VAR estimator)

**Statement.**
The method is as follows. For each horizon $h$ estimate a predictive regression (15.12) to obtain the leading coefficient matrix estimator $\widehat{𝑩} _ {1}$. The estimator is $\widehat{\mathrm{IRF}}(h)=\widehat{𝑩} _ {1}$ and is known as the **local projection** estimator.

**Referenced equations:**

$$
    Y _ {t+h}=b _ {0}+𝑩 _ {1} Y _ {t}+\cdots+𝑩 _ {p} Y _ {t-p+1}+u _ {t} . \qquad (15.12)
$$

$$
    Y _ {t+h}=\widehat{b} _ {0}+\widehat{𝑩} _ {1} Y _ {t}+\cdots+\widehat{𝑩} _ {p} Y _ {t-p+1}+\widehat{u} _ {t} . \qquad (15.13)
$$

**Note (addendum).** Mathematical completion: At horizon $h = 1$, the predictive regression (15.13) is identically the $\mathop{\mathrm{VAR}}\nolimits(p)$ regression (shifted by one index), so $\widehat{\mathop{\mathrm{IRF}}\nolimits} _ {\mathrm{LP}}(1) \equiv \widehat{𝑨} _ 1 \equiv \widehat{\mathop{\mathrm{IRF}}\nolimits} _ {\mathrm{VAR}}(1)$ in every finite sample. For $h \ge 2$, if the true data-generating process is a stationary $\mathop{\mathrm{VAR}}\nolimits(p)$ (`Theorem 15.12`), both $\widehat{𝑩} _ 1$ and $g _ h(\widehat{𝑨})$ are consistent for $\Theta _ h$ (`Theorem 15.9`, `Theorem 15.13`), with the plug-in $\mathop{\mathrm{VAR}}\nolimits(p)$ estimator achieving smaller asymptotic variance under conditional homoskedasticity by Cramér-Rao / Gaussian MLE efficiency (Lütkepohl (2005, Proposition 3.4)). More generally, Plagborg-Møller and Wolf (2021, Proposition 1) prove that in population with unrestricted infinite lag order ($p = \infty$), local projections and VARs identify the *exact same* linear projection impulse responses even when the underlying process is non-invertible or nonlinear; for *finite* lag length $p \lt \infty$ under $\mathop{\mathrm{VAR}}\nolimits(p)$ misspecification, $\widehat{𝑩} _ 1$ estimates the direct $p$-lag projection coefficient rather than $\Theta _ h$, trading lower misspecification bias at horizon $h$ against larger estimation variance (Kilian and Lütkepohl (2017, Section 12.8)). Note also that structural LP inference still requires estimating a structural impact matrix $𝑩$ (via VAR residuals, Cholesky, or external instruments) and applying a joint Delta-method or block/wild bootstrap covariance adjustment.

**Note.** Introduced by Jordà (2005); motivated by the identity $\Theta _ h = 𝑩 _ 1$ under a VAR($p$) process and requiring Newey-West standard errors because the $h$-step predictive error is serially correlated. Section 15.16 Local Projection Estimator. Source passage: Ch_15/Ch_15.md, lines 560-560; manuscript p. 525.

**Note (references).** (1) Jordà, Òscar (2005): “Estimation and inference of impulse responses by local projections,” *American Economic Review*, 95, 161-182. · [DOI 10.1257/0002828053828518](https://doi.org/10.1257/0002828053828518) (2) Kilian, Lutz and Helmut Lütkepohl: (2017): *Structural Vector Autoregressive Analysis*, Cambridge University Press. · [DOI 10.1017/9781108164818](https://doi.org/10.1017/9781108164818) (3) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (4) Plagborg-Møller, Mikkel and Christian K. Wolf (2021): “Local projections and VARs estimate the same impulse responses,” *Econometrica*, 89, 955-980. · [DOI 10.3982/ecta17813](https://doi.org/10.3982/ecta17813)

---

### Definition (15.17 Durbin and Chang-Sakata residual regression estimators)

**Depends on:** Definition (15.4 multivariate Wold lag polynomial), Definition (15.5 impulse response function), Definition (15.9 VAR least squares estimator), Definition (15.11 VAR covariance matrix estimators), Definition (15.14 least squares predictive VAR estimator)

**Statement.**
If the innovations $e _ {t}$ were observed it would be natural to directly estimate the coefficients of the multivariate Wold decomposition. We would pick a maximum horizon $h$ and then estimate the equation

$$
    Y _ {t}=\mu+\Theta _ {1} e _ {t-1}+\Theta _ {2} e _ {t-2}+\cdots+\Theta _ {h} e _ {t-h}+u _ {t}
$$

where

$$
    u _ {t}=e _ {t}+\sum _ {\ell=h+1}^{\infty} \Theta _ {\ell} e _ {t-\ell} .
$$

The variables $\left(e _ {t-1}, \ldots, e _ {t-h}\right)$ are uncorrelated with $u _ {t}$ so the least squares estimator of the coefficients is consistent and asymptotically normal. Since $u _ {t}$ is serially correlated the Newey-West method should be used to calculate standard errors.

In practice the innovations $e _ {t}$ are not observed. If they are replaced by the residuals $\widehat{e} _ {t}$ from an estimated VAR(p) then we can estimate the coefficients by least squares applied to the equation

$$
    Y _ {t}=\mu+\Theta _ {1} \widehat{e} _ {t-1}+\Theta _ {2} \widehat{e} _ {t-2}+\cdots+\Theta _ {h} \widehat{e} _ {t-h}+\widehat{u} _ {t} .
$$

This idea originated with Durbin (1960).

This is a two-step estimator with generated regressors. (See Section 12.26.) The impulse response estimators are consistent and asymptotically normal but with a non-standard covariance matrix due to the two-step estimation. Conventional, robust, and Newey-West standard errors do not account for this without modification.

Chang and Sakata (2007) proposed a simplified version of the Durbin regression. Notice that for any horizon $h$ we can rewrite the Wold decomposition as

$$
    Y _ {t+h}=\mu+\Theta _ {h} e _ {t}+v _ {t+h}
$$

where

$$
    v _ {t}=\sum _ {\ell=0}^{h-1} \Theta _ {\ell} e _ {t-\ell}+\sum _ {\ell=h+1}^{\infty} \Theta _ {\ell} e _ {t-\ell} .
$$

The regressor $e _ {t}$ is uncorrelated with $v _ {t+h}$. Thus $\Theta _ {h}$ can be estimated by a regression of $Y _ {t+h}$ on $e _ {t}$. In practice we can replace $e _ {t}$ by the least squares residual $\widehat{e} _ {t}$ from an estimated VAR(p) to estimate the regression

$$
    Y _ {t+h}=\mu+\Theta _ {h} \widehat{e} _ {t}+\widehat{v} _ {t+h} . \qquad (15.14)
$$

Similar to the Durbin regression the Chang-Sakata estimator is a two-step estimator with a generated regressor. However, as it takes the form studied in Section 12.27 it can be shown that the Chang-Sakata two-step estimator has the same asymptotic distribution as the idealized one-step estimator as if $e _ {t}$ were observed. Thus the standard errors do not need to be adjusted for generated regressors which is an advantage. The errors are serially correlated so Newey-West standard errors should be used. The variance of the error $v _ {t+h}$ is larger than the variance of the error $u _ {t}$ in the Durbin regression so the Chang-Sakata estimator may be less precise than the Durbin estimator.

Chang and Sakata (2007) also point out the following implication of the FWL theorem. The least squares slope estimator in (15.14) is algebraically identical ${ }^{1}$ to the slope estimator $\widehat{𝑩} _ {1}$ in a predictive regression with $p-1$ lags. Thus the Chang-Sakata estimator is similar to a local projection estimator.

**Referenced equations:**

$$
    Y _ {t}=\mu+\sum _ {\ell=0}^{\infty} \Theta _ {\ell} e _ {t-\ell} \qquad (15.3)
$$

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{a}} & =\left(𝑰 _ {n} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right) \widehat{\Omega} _ {M}\left(𝑰 _ {n} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right) \cr
    \widehat{\Omega} _ {M} & =\sum _ {\ell=-M}^{M} w _ {\ell} \sum _ {1 \leq t-\ell \leq n}\left(\widehat{e} _ {t-\ell} \otimes X _ {t-\ell}\right)\left(\widehat{e} _ {t}^{\prime} \otimes X _ {t}^{\prime}\right) \cr
    w _ {\ell} & =1-\frac{\vert\ell\vert}{M+1} .
    \end{aligned}
    \qquad (15.11)
$$

$$
    Y _ {t+h}=\widehat{b} _ {0}+\widehat{𝑩} _ {1} Y _ {t}+\cdots+\widehat{𝑩} _ {p} Y _ {t-p+1}+\widehat{u} _ {t} . \qquad (15.13)
$$

**Note (addendum).** Mathematical completion: Two exact algebraic and asymptotic points clarify the Chang-Sakata regression (15.14) ($Y _ {t+h} = \mu + \Theta _ h \widehat{e} _ t + \widehat{v} _ {t+h}$, where $\widehat{e} _ t = Y _ t - \widehat{𝑨}^{\prime}X _ t$ is the OLS residual from a $\mathop{\mathrm{VAR}}\nolimits(p)$ on $X _ t = (1, Y _ {t-1}^{\prime}, \dots, Y _ {t-p}^{\prime})^{\prime}$). First (**FWL lag count**): because $X _ t$ contains an intercept and **$p$ lags** $(Y _ {t-1}, \dots, Y _ {t-p})$, $\sum _ {t=1}^n X _ t \widehat{e} _ t^{\prime} = 𝟎$ (in particular $\sum _ {t=1}^n \widehat{e} _ t = 𝟎$); by the Frisch-Waugh-Lovell theorem (`Theorem 3.2`) on the common sample $t = 1, \dots, n - h$, the OLS slope $\widehat{\Theta} _ h = (\sum _ t Y _ {t+h}\widehat{e} _ t^{\prime})(\sum _ t \widehat{e} _ t \widehat{e} _ t^{\prime})^{-1}$ in (15.14) is algebraically identical to the leading slope $\widehat{𝑩} _ 1$ on $Y _ t$ in the predictive regression $Y _ {t+h} = \widetilde{b} _ 0 + \widetilde{𝑩} _ 1 Y _ t + \widetilde{𝑩} _ 2 Y _ {t-1} + \dots + \widetilde{𝑩} _ {p+1}Y _ {t-p} + \widetilde{u} _ t$ containing **$p$ lags beyond $Y _ t$**—which is predictive $\mathop{\mathrm{VAR}}\nolimits(p + 1)$ in the indexing of (15.12) (i.e., Montiel Olea and Plagborg-Møller (2021, Proposition 1)'s lag-augmented local projection, rather than $p - 1$ lags; a $(p - 1)$-lag predictive regression after $Y _ t$ corresponds to first-stage $\mathop{\mathrm{VAR}}\nolimits(p - 1)$ residuals). Second (**generated-regressor asymptotics vs `Theorem 12.12`**): in $Y _ {t+h} = \mu + \Theta _ h e _ t + v _ {t+h}$, the error $v _ {t+h} = \sum _ {\ell=0}^{h-1} \Theta _ {\ell}e _ {t+h-\ell} + \sum _ {k=1}^{\infty} \Theta _ {h+k}e _ {t-k}$ generally satisfies $𝔼[v _ {t+h}X _ t^{\prime}] \ne 𝟎$ whenever $\Theta _ {h+1} \ne 𝟎$ (unlike `Theorem 12.12`, where *both* $\widehat{W} _ i = \widehat{𝑨}^{\prime}Z _ i$ and $\widehat{u} _ i$ are included in the second-stage regression so the error is orthogonal to $Z _ i$). Expanding $\sqrt{n}(\widehat{\Theta} _ h - \Theta _ h) = \big(\frac{1}{\sqrt{n}}\sum _ t v _ {t+h}e _ t^{\prime} - (\frac{1}{n}\sum _ t v _ {t+h}X _ t^{\prime})\sqrt{n}(\widehat{𝑨} - 𝑨)\big)\widehat{\Sigma}^{-1}$ shows that replacing $e _ t$ by $\widehat{e} _ t$ projects $v _ {t+h}$ off $X _ t$, replacing $v _ {t+h}$ in the asymptotic score by $u _ {t,\mathrm{LP}(p+1)} := v _ {t+h} - 𝒫[v _ {t+h} \mid X _ t]$ (which equals $\sum _ {\ell=0}^{h-1} \Theta _ {\ell}e _ {t+h-\ell}$ when $Y _ t$ is a $\mathop{\mathrm{VAR}}\nolimits(p)$, giving *smaller* asymptotic variance than idealized regression on true $e _ t$ without $X _ t$, while naive Newey-West applied directly to $\widehat{v} _ {t+h}\widehat{e} _ t^{\prime}$ in (15.14) without controlling for $X _ t$ is conservative whenever $𝔼[v _ {t+h}X _ t^{\prime}] \ne 𝟎$).

**Note.** Footnote 1 notes that the Frisch-Waugh-Lovell algebraic equivalence between the slope estimator in (15.14) and $\widehat{𝑩} _ 1$ in a $(p - 1)$-lag predictive regression holds if the sample lengths are adjusted. Section 15.17 Regression on Residuals. Source passage: Ch_15/Ch_15.md, lines 574-618; manuscript p. 526-527.

**Note (references).** (1) Chang, Pao Li and Shinichi Sakata (2007): “Estimation of impulse response functions using long autoregression,” *Econometrics Journal*, 10, 453-469. · [DOI 10.1111/j.1368-423x.2007.00216.x](https://doi.org/10.1111/j.1368-423x.2007.00216.x) (2) Durbin, James (1960): “The fitting of time-series models,” *Revue de l’Institut International de Statistique*, 28, 233-44. · [DOI 10.2307/1401322](https://doi.org/10.2307/1401322) (3) Montiel Olea, José Luis and Mikkel Plagborg-Møller (2021): “Local projection inference is simpler and more robust than you think,” *Econometrica*, 89, 1789-1823. · [DOI 10.3982/ecta18756](https://doi.org/10.3982/ecta18756)

---

### Definition (15.18 orthogonalized shocks and Cholesky recursive structure)

**Depends on:** Definition (15.3 multivariate linear projection and innovations), Definition 15.1

**Statement.**
The natural solution is to orthogonalize the innovations so that they are uncorrelated and then view the orthogonalized errors as the fundamental "shocks". Recall that $e _ {t}$ is mean zero with covariance matrix $\Sigma$. We can factor $\Sigma$ into the product of an $m \times m$ matrix $𝑩$ with its transpose $\Sigma=𝑩 𝑩^{\prime}$. The matrix $𝑩$ is called a "square root" of $\Sigma$. (See Section A.13.) Define $\varepsilon _ {t}=𝑩^{-1} e _ {t}$. The random vector $\varepsilon _ {t}$ has mean zero and covariance matrix $𝑩^{-1} \Sigma 𝑩^{-1 \prime}=𝑩^{-1} 𝑩 𝑩^{\prime} 𝑩^{-1 \prime}=𝑰 _ {m}$. The elements $\varepsilon _ {t}=\left(\varepsilon _ {1 t}, \ldots, \varepsilon _ {m t}\right)$ are mutually uncorrelated. We can write the innovations as a function of the orthogonalized errors as

$$
    e _ {t}=𝑩 \varepsilon _ {t} . \qquad (15.15)
$$

To distinguish $\varepsilon _ {t}$ from $e _ {t}$ we will typically call $\varepsilon _ {t}$ the "orthogonalized shocks" or more simply as the "shocks" and continue to call $e _ {t}$ the "innovations".

When $m\gt1$ there is not a unique square root matrix $𝑩$ so there is not a unique orthogonalization. The most common choice (and was originally advocated by Sims (1980)) is the Cholesky decomposition (see Section A.16). This sets $𝑩$ to be **lower triangular**, meaning that it takes the form

$$
    𝑩=\left[\begin{array}{ccc}
    b _ {11} & 0 & 0 \cr
    b _ {21} & b _ {22} & 0 \cr
    b _ {31} & b _ {32} & b _ {33}
    \end{array}\right]
$$

with non-negative diagonal elements. We can write the Cholesky decomposition of a matrix $𝑨$ as $𝑪=$ $\mathop{\mathrm{chol}}\nolimits(𝑨)$ which means that $𝑨=𝑪 𝑪^{\prime}$ with $𝑪$ lower triangular. We thus set

$$
    𝑩=\mathop{\mathrm{chol}}\nolimits(\Sigma) . \qquad (15.16)
$$

Equivalently, the innovations are related to the orthogonalized shocks by the equations

$$
    \begin{aligned}
    & e _ {1 t}=b _ {11} \varepsilon _ {1 t} \cr
    & e _ {2 t}=b _ {21} \varepsilon _ {1 t}+b _ {22} \varepsilon _ {2 t} \cr
    & e _ {3 t}=b _ {31} \varepsilon _ {1 t}+b _ {31} \varepsilon _ {2 t}+b _ {33} \varepsilon _ {3 t} .
    \end{aligned}
$$

This structure is **recursive**. The innovation $e _ {1 t}$ is a function only of the single shock $\varepsilon _ {1 t}$. The innovation $e _ {2 t}$ is a function of the shocks $\varepsilon _ {1 t}$ and $\varepsilon _ {2 t}$, and the innovation $e _ {3 t}$ is a function of all three shocks. Another way of looking at the structure is that the first shock $\varepsilon _ {1 t}$ affects all three innovationa, the second shock $\varepsilon _ {2 t}$ affects $e _ {2 t}$ and $e _ {3 t}$, and the third shock $\varepsilon _ {3 t}$ only affects $e _ {3 t}$.

A recursive structure is an exclusion restriction. The recursive structure excludes $\varepsilon _ {2 t}$ and $\varepsilon _ {3 t}$ contemporeneously affecting $e _ {1 t}$, and excludes $\varepsilon _ {3 t}$ contemporeneously affecting $e _ {2 t}$.

When using the Cholesky decomposition the recursive structure is determined by the ordering of the variables in the system. The order matters and is the key identifying assumption. We will return to this issue later.

Finally, we mention that the system (15.15) is equivalent to the system

$$
    𝑨 e _ {t}=\varepsilon _ {t} \qquad (15.17)
$$

where $𝑨=𝑩^{-1}$ is lower triangular when $𝑩$ is lower triangular. The representation (15.15) is more convenient, however, for most of our purposes.

**Referenced equations:**

$$
    \Sigma=𝔼\left[e _ {t} e _ {t}^{\prime}\right] . \qquad (15.6)
$$

**Note (printed slip).** In the three-variable recursive system, the third equation prints $e _ {3t} = b _ {31} \varepsilon _ {1t} + b _ {31} \varepsilon _ {2t} + b _ {33} \varepsilon _ {3t}$; read $b _ {32} \varepsilon _ {2t}$ for the second term.

**Note (addendum).** Mathematical completion: Defining $\varepsilon _ t = 𝑩^{-1}e _ t$ with $\mathop{\mathrm{var}}\nolimits[\varepsilon _ t] = 𝑰 _ m$ and unique lower-triangular Cholesky factor $𝑩 = \mathop{\mathrm{chol}}\nolimits(\Sigma)$ requires **strict positive definiteness** ${\Sigma \gt 0}$ (`Definition (A.16 Cholesky decomposition)`), under which $𝑩$ is uniquely determined with **strictly positive** diagonal entries $b _ {ii} \gt 0$ ($i = 1, \dots, m$) and $\det 𝑩 = \prod _ {i=1}^m b _ {ii} = (\det\Sigma)^{1/2} \gt 0$ (if ${\Sigma \ge 0}$ is singular, $𝑩^{-1}$ does not exist and Cholesky factors need not be unique). For ${\Sigma \gt 0}$, the complete equivalence class of real $m \times m$ square roots satisfying $\widetilde{𝑩}\widetilde{𝑩}^{\prime} = \Sigma$ is $\widetilde{𝑩} = \mathop{\mathrm{chol}}\nolimits(\Sigma)𝑸$ as $𝑸$ ranges over the orthogonal group $O(m) = \lbrace 𝑸 \in ℝ^{m \times m} : 𝑸𝑸^{\prime} = 𝑰 _ m\rbrace$ of dimension $m(m - 1)/2$ (Arias, Rubio-Ramírez, and Waggoner (2018, Section 2.2)). Permuting the variable order to $𝑷Y _ t$ for a permutation matrix $𝑷 \ne 𝑰 _ m$ replaces $𝑩$ by $𝑷^{\prime}\mathop{\mathrm{chol}}\nolimits(𝑷\Sigma 𝑷^{\prime})$, which differs from $𝑩$ whenever $\Sigma$ is non-diagonal; an ordering-invariant non-structural alternative is the Generalized IRF $\psi _ j^g(h) = \sigma _ {jj}^{-1/2}\Theta _ h \Sigma 𝒆 _ j$ of Pesaran and Shin (1998, Proposition 3.1), which coincides with the first Cholesky column ($j = 1$) and coincides with column $j \gt 1$ iff $\sigma _ {ij} = 0$ for all $i \lt j$.

**Note.** Section 15.18 Orthogonalized Shocks. Source passage: Ch_15/Ch_15.md, lines 624-670; manuscript p. 527-528.

**Note (references).** (1) Arias, J. E., Rubio-Ramírez, J. F. and Waggoner, D. F. (2018). "Inference based on structural vector autoregressions identified with sign and zero restrictions: Theory and applications." Econometrica 86(2), 685–720. · [DOI 10.3982/ECTA14468](https://doi.org/10.3982/ECTA14468) (2) Pesaran, H. H. and Shin, Y. (1998). "Generalized impulse response analysis in linear multivariate models." Economics Letters 58(1), 17–29. · [DOI 10.1016/S0165-1765(97)00214-0](https://doi.org/10.1016/S0165-1765(97)00214-0) (3) Sims, Christopher A. (1980): “Macroeconomics and reality,” *Econometrica*, 48, 1-48. · [DOI 10.2307/1912017](https://doi.org/10.2307/1912017)

---

### Definition (15.19 orthogonalized and cumulative orthogonalized impulse response functions)

**Depends on:** Definition (15.4 multivariate Wold lag polynomial), Definition (15.5 impulse response function), Definition (15.18 orthogonalized shocks and Cholesky recursive structure)

**Statement.**
We have defined the impulse response function as the change in the time $t$ projection of the variables $Y _ {t+h}$ due to the innovation $e _ {t}$. As we discussed in the previous section, since the innovations are contemporeneously correlated it makes better sense to focus on changes due to the orthogonalized shocks $\varepsilon _ {t}$. Consequently we define the **orthgonalized impulse response function (OIRF)** as

$$
    \mathop{\mathrm{OIRF}}\nolimits(h)=\frac{\partial}{\partial \varepsilon _ {t}^{\prime}} 𝒫 _ {t}\left[Y _ {t+h}\right] .
$$

We can write the multivariate Wold representation as

$$
    Y _ {t}=\mu+\sum _ {\ell=0}^{\infty} \Theta _ {\ell} e _ {t-\ell}=\mu+\sum _ {\ell=0}^{\infty} \Theta _ {\ell} 𝑩 \varepsilon _ {t-\ell}
$$

where $𝑩$ is from (15.16). We deduce that

$$
    \mathop{\mathrm{OIRF}}\nolimits(h)=\Theta _ {h} 𝑩=\mathop{\mathrm{IRF}}\nolimits(h) 𝑩 .
$$

This is the non-orthogonalized impulse response matrix multiplied by the matrix square root $𝑩$.

Write the rows of the matrix $\Theta _ {h}$ as

$$
    \Theta _ {h}=\left[\begin{array}{c}
    \theta _ {1 h}^{\prime} \cr
    \theta _ {m h}^{\prime}
    \end{array}\right]
$$

and the columns of the matrix $𝑩$ as $𝑩=\left[b _ {1}, \ldots, b _ {m}\right]$. We can see that

$$
    \mathrm{OIRF} _ {i j}(h)=\left[\Theta _ {h} 𝑩\right] _ {i j}=\theta _ {i h}^{\prime} b _ {j} .
$$

There are $m^{2}$ such responses for each horizon $h$.

The **cumulative orthogonalized impulse response function (COIRF)** is

$$
    \mathop{\mathrm{COIRF}}\nolimits(h)=\sum _ {\ell=1}^{h} \mathop{\mathrm{OIRF}}\nolimits(\ell)=\sum _ {\ell=1}^{h} \Theta _ {\ell} 𝑩 .
$$

**Referenced equations:**

$$
    Y _ {t}=\mu+\sum _ {\ell=0}^{\infty} \Theta _ {\ell} e _ {t-\ell} \qquad (15.3)
$$

$$
    e _ {t}=𝑩 \varepsilon _ {t} . \qquad (15.15)
$$

$$
    𝑩=\mathop{\mathrm{chol}}\nolimits(\Sigma) . \qquad (15.16)
$$

**Note (addendum).** Mathematical completion: Under `Theorem 15.2` with ${\Sigma \gt 0}$ and any invertible factor $𝑩$ satisfying $𝑩𝑩^{\prime} = \Sigma$, $\varepsilon _ t = 𝑩^{-1}e _ t$ is $m$-dimensional white noise with $\mathop{\mathrm{var}}\nolimits[\varepsilon _ t] = 𝑰 _ m$ and $ℳ _ t = ℳ _ {t-1} \oplus \mathop{\mathrm{span}}\nolimits\lbrace\varepsilon _ {1t}, \dots, \varepsilon _ {mt}\rbrace$, so $𝒫 _ t[Y _ {t+h}] - 𝒫 _ {t-1}[Y _ {t+h}] = \Theta _ h 𝑩\varepsilon _ t$ $ℙ$-a.s. and $\mathop{\mathrm{OIRF}}\nolimits(h) = 𝔼[Y _ {t+h}\varepsilon _ t^{\prime}] = \Theta _ h 𝑩$ (`Result (15.5 impulse response equals Wold coefficient)`), with impact matrix $\mathop{\mathrm{OIRF}}\nolimits(0) = \Theta _ 0 𝑩 = 𝑩$. As in `Definition (15.5 cumulative and long-run impulse response)`, when variable $i$ enters the VAR in first differences $\Delta Z _ {it}$, recovering the exact level response of $Z _ {i,t+h} = Z _ {i,t-1} + \sum _ {\ell=0}^h \Delta Z _ {i,t+\ell}$ to a unit structural shock $\varepsilon _ {jt}$ requires summing from $\ell = 0$ rather than $\ell = 1$, i.e., $\sum _ {\ell=0}^h \mathop{\mathrm{OIRF}}\nolimits _ {ij}(\ell) = b _ {ij} + \sum _ {\ell=1}^h \theta _ {i\ell}^{\prime}b _ j$ (which differs from the printed $\ell = 1$ sum whenever $b _ {ij} \ne 0$, i.e., whenever $j \le i$ under Cholesky ordering).

**Note.** Section 15.19 Orthogonalized Impulse Response Function. Source passage: Ch_15/Ch_15.md, lines 674-715; manuscript p. 528.

---

[Previous part](part_02.md) · [Next part](part_04.md)
