[Econometrics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.10

**Depends on:** Theorem 16.9, Theorem 14.9

**Regime.** Random walk $Y _ t = Y _ {t-1} + e _ t$ under the assumptions of Theorem 16.9, estimated by OLS without intercept.

**Delivers.** Dickey-Fuller T limit distribution $T = (\widehat{\alpha} - 1) / s(\widehat{\alpha}) \xrightarrow{d} (\int _ 0^1 W dW) / (\int _ 0^1 W^2)^{1/2}$ for the classical homoskedastic t-ratio.

**Statement.**
**Theorem 16.10 Dickey-Fuller T Distribution** Under the assumptions of Theorem 16.9

$$
    T=\frac{\widehat{\alpha}-1}{s(\widehat{\alpha})} \underset{d}{\longrightarrow} \frac{\int _ {0}^{1} W d W}{\left(\int _ {0}^{1} W^{2}\right)^{1 / 2}} .
$$

**Proof.**


$$
    \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {t=1}^{n-1} \widehat{e} _ {t+t}^{2}=\frac{1}{n} \sum _ {t=1}^{n-1} e _ {t+t}^{2}-\frac{1}{n} \frac{\left(\frac{1}{n} \sum _ {t=1}^{n-1} Y _ {t} e _ {t+1}\right)^{2}}{\frac{1}{n^{2}} \sum _ {t=1}^{n-1} Y _ {t}^{2}}=\frac{1}{n} \sum _ {t=1}^{n-1} e _ {t+t}^{2}+o _ {p}(1) \underset{p}{\longrightarrow} \sigma^{2} .
$$

Then

$$
    T=\frac{\frac{1}{n} \sum _ {t=1}^{n-1} Y _ {t} e _ {t+1}}{\left(\frac{1}{n^{2}} \sum _ {t=1}^{n-1} \mkern0mu Y _ {t}^{2}\right)^{1 / 2} \widehat{\sigma}} \underset{d}{\longrightarrow} \frac{\sigma^{2} \int _ {0}^{1} W d W}{\left(\sigma^{2} \int _ {0}^{1} W^{2}\right)^{1 / 2} \sigma}=\frac{\int _ {0}^{1} W d W}{\left(\int _ {0}^{1} W^{2}\right)^{1 / 2}} .
$$

**Note (printed slip).** In the proof's variance-consistency display, the summands print $\widehat{e} _ {t+t}^2$ and $e _ {t+t}^2$ (twice) with subscript $t+t$; read $\widehat{e} _ {t+1}^2$ and $e _ {t+1}^2$.

**Note (addendum).** Mathematical completion: Assume $\sigma^{2} = 𝔼[e _ {t}^{2}] \gt 0$ and $ℱ _ {0}$-measurable finite $Y _ {0}$ as in `Theorem 16.9` (noting also that whether the OLS variance estimator divides by $n$, $n - 1$, or $n - 2$ for the $n - 1$ effective observations $t = 2, \dots, n$, the ratio to $n$ tends to ${1}$, so $s(\widehat{\alpha}) = \widehat{\sigma}(\sum _ {t=1}^{n-1}Y _ {t}^{2})^{-1/2}(1 + o(1))$ has identical limit). Because $\widehat{\sigma}^{2} = \frac{1}{n}\sum _ {t=1}^{n-1}e _ {t+1}^{2} - \frac{1}{n}\frac{(n^{-1}\sum _ {t=1}^{n-1}Y _ {t}e _ {t+1})^{2}}{n^{-2}\sum _ {t=1}^{n-1}Y _ {t}^{2}} = \sigma^{2} + o _ {p}(1) - n^{-1}O _ {p}(1) \xrightarrow{p} \sigma^{2} \gt 0$ (by `Theorem 14.9` and `Theorem 16.9`) converges in probability to a strictly positive *constant*, Slutsky's theorem (`Theorem 6.7`) combines $\widehat{\sigma} \xrightarrow{p} \sigma$ with the *joint* convergence $\bigl(n^{-1}\sum _ {t=1}^{n-1}Y _ {t}e _ {t+1},\thinspace n^{-2}\sum _ {t=1}^{n-1}Y _ {t}^{2}\bigr) \xrightarrow{d} \bigl(\sigma^{2}\int _ {0}^{1}W\thinspace dW,\thinspace \sigma^{2}\int _ {0}^{1}W^{2}\bigr)$ established in `Theorem 16.9` and $\int _ {0}^{1}W^{2} \gt 0$ a.s. to give $T \xrightarrow{d} (\int _ {0}^{1}W\thinspace dW)/(\int _ {0}^{1}W^{2})^{1/2}$. Crucially, conditional heteroskedasticity ($𝔼[e _ {t}^{2} \mid ℱ _ {t-1}] \ne \sigma^{2}$) leaves this limit completely pivotal provided $(e _ {t}, ℱ _ {t})$ is a strictly stationary, ergodic MDS with $0 \lt \sigma^{2} \lt \infty$; by contrast, when $e _ {t}$ is serially correlated (`Theorem 16.4` with $\omega^{2} = \sigma _ {e}^{2} + 2\lambda \gt 0$, ${\lambda \ne 0}$), $T \xrightarrow{d} \frac{\omega}{\sigma _ {e}}\frac{\int _ {0}^{1}W\thinspace dW}{\left(\int _ {0}^{1}W^{2}\right)^{1/2}} + \frac{\lambda}{\omega\sigma _ {e}\left(\int _ {0}^{1}W^{2}\right)^{1/2}}$ becomes non-pivotal, which Phillips and Perron (1988, Equations (6)–(8)) remove nonparametrically via $Z _ {\alpha} := n(\widehat{\alpha} - 1) - \widehat{\lambda}/\bigl(n^{-2}\sum _ {t=1}^{n-1}Y _ {t}^{2}\bigr)$ and $Z _ {t} := (\widehat{\sigma}/\widehat{\omega})T - \widehat{\lambda}/\bigl[\widehat{\omega}\bigl(n^{-2}\sum _ {t=1}^{n-1}Y _ {t}^{2}\bigr)^{1/2}\bigr]$ using a consistent HAC estimator $\widehat{\omega}^{2} = \widehat{\sigma}^{2} + 2\widehat{\lambda} \xrightarrow{p} \omega^{2}$.

**Note.** The commentary names this limit law the Dickey-Fuller T distribution. Section 16.9 Estimation of an AR(1). Source passage: Ch_16/Ch_16.md, lines 487-491; proof lines 1454-1466; manuscript p. 562.

**Note (references).** (1) Phillips, Peter C. B. and Pierre Perron (1988): “Testing for a unit root in time series regression,” *Biometrika*, 75, 335-346. · [DOI 10.1093/biomet/75.2.335](https://doi.org/10.1093/biomet/75.2.335)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/DickeyFullerTLimit.lean#L201-L283)
