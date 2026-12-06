[Econometrics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.14

**Depends on:** Definition (16.13 Augmented Dickey-Fuller statistic), Definition 16.1, Definition 16.4

**Regime.** Unit root AR(p) process $a(\mathrm{L})\Delta Y _ t = e _ t$ with invertible $(p-1)$-order lag polynomial $a(z)$ and stationary MDS $(e _ t, ℱ _ t)$ with finite variance $\sigma^2$.

**Delivers.** Asymptotic null distribution $\mathrm{ADF} \xrightarrow{d} (\int _ 0^1 U dW)/(\int _ 0^1 U^2)^{1/2} = \xi$ across no-intercept, fitted-intercept, and fitted-trend specifications, and asymptotic size $\alpha$ of the left-tailed test $\mathrm{ADF} \lt Z _ \alpha$.

**Statement.**
**Theorem 16.14** Assume that $Y _ {t}$ satisfies $a(\mathrm{\nobreakspace L}) \Delta Y _ {t}=e _ {t}$ where $a(z)$ is a $p-1$ order invertible lag polynomial and $\left(e _ {t}, \Im _ {t}\right)$ is a stationary MDS with finite variance $\sigma^{2}$. Then

$$
    \mathrm{ADF} \underset{d}{\rightarrow} \frac{\int _ {0}^{1} U d W}{\left(\int _ {0}^{1} U^{2}\right)^{1 / 2}} \stackrel{\text { def }}{=} \xi
$$

where $W$ is Brownian motion. The process $U$ depends on the fitted deterministic components:

1. Case 1: No intercept or trend. $U(r)=W(r)$.
2. Case 2: Fitted intercept (demeaned data). $U(r)=W(r)-r \int _ {0}^{1} W$.
3. Case 3: Fitted intercept and trend (detrended data). $U(r)=W(r)-$ $X(r)^{\prime}\left(\int _ {0}^{1} X X^{\prime}\right)^{-1}\left(\int _ {0}^{1} X W\right)$ where $X(r)=(1, r)^{\prime}$.

Let $Z _ {\alpha}$ satisfy $ℙ\left[\xi \leq Z _ {\alpha}\right]=\alpha$. The test "Reject $ℍ _ {0}$ if $\mathrm{ADF}\lt Z _ {\alpha}$" has asymptotic size $\alpha$.

**Proof.** Not proved in source.

**Note (printed slip).** The statement prints the filtration symbol as Fraktur $(e _ t, \Im _ t)$; read $(e _ t, ℱ _ t)$.

**Note (printed slip).** Case 2 (fitted intercept) prints $U(r) = W(r) - r\int _ 0^1 W$ with an extraneous factor $r$; for demeaned standard Brownian motion read $U(r) = W(r) - \int _ 0^1 W$, matching $W^\ast(r)$ in Theorem 16.11.

**Note (addendum).** Mathematical completion (omitted proof of ADF asymptotic null distribution): Assume $(e _ {t}, ℱ _ {t})$ is a strictly stationary, ergodic MDS with $0 \lt \sigma^{2} = 𝔼[e _ {t}^{2}] \lt \infty$ (unlike `Theorem 16.13`'s $\sqrt{n}(\widehat{\beta} - \beta)$ normal block, `Theorem 16.14` requires only finite *second* moments $0 \lt \sigma^{2} \lt \infty$ without fourth moments, because Cauchy–Schwarz gives $𝔼\Vert X _ {t-1}e _ {t}\Vert \le (𝔼\Vert X _ {t-1}\Vert^{2}𝔼[e _ {t}^{2}])^{1/2} \lt \infty$, so $n^{-1}\sum _ {t=p+1}^{n}X _ {t-1}e _ {t} \xrightarrow{p} 𝔼[X _ {t-1}e _ {t}] = 0$ by `Theorem 14.9`!). Proof for all three cases simultaneously: Let $d _ {t}$ be empty (Case 1), ${1}$ (Case 2, where $U(r) = W^{\ast}(r) = W(r) - \int _ {0}^{1}W(s)\thinspace ds$), or $(1, t)^{\prime}$ (Case 3, where $U(r) = W^{\ast\ast}(r){}$). First partial out $d _ {t}$ over $t = p + 1, \dots, n$ by `Theorem 3.5` (Frisch–Waugh–Lovell) to obtain $Y _ {t-1}^{d}$ and $X _ {t-1}^{d}$; since $𝔼[X _ {t-1}] = 0$, $n^{-1}\sum _ {t=p+1}^{n}X _ {t-1}^{d}X _ {t-1}^{d\prime} \xrightarrow{p} 𝑸 = 𝔼[X _ {t-1}X _ {t-1}^{\prime}] \gt 0$ and $n^{-1}\sum _ {t=p+1}^{n}X _ {t-1}^{d}e _ {t} \xrightarrow{p} 0$ by `Theorem 14.9`. Next partial out $X _ {t-1}^{d}$ from $Y _ {t-1}^{d}$: $\widetilde{Y} _ {t-1} := Y _ {t-1}^{d} - X _ {t-1}^{d\prime}\bigl(\sum _ {s=p+1}^{n}X _ {s-1}^{d}X _ {s-1}^{d\prime}\bigr)^{-1}\sum _ {s=p+1}^{n}X _ {s-1}^{d}Y _ {s-1}^{d}$. Because $n^{-1/2}Y _ {\lfloor nr \rfloor}^{d} \xrightarrow{d} \omega U(r)$ in $\ell^{\infty}([0, 1])$ (`Theorem 16.3` and `Theorem 16.5`, with $\omega = \sigma / a(1) \gt 0$ since $a(1) \gt 0$), `Theorem 16.12` gives $n^{-3/2}\sum _ {t=p+1}^{n}X _ {t-1}^{d}Y _ {t-1}^{d} \xrightarrow{p} 0$. Hence: (i) $n^{-2}\sum _ {t=p+1}^{n}\widetilde{Y} _ {t-1}^{2} = n^{-2}\sum _ {t=p+1}^{n}(Y _ {t-1}^{d})^{2} + o _ {p}(n^{-1}) \xrightarrow{d} \omega^{2}\int _ {0}^{1}U(r)^{2}\thinspace dr \gt 0$ a.s.; (ii) $n^{-1}\sum _ {t=p+1}^{n}\widetilde{Y} _ {t-1}e _ {t}$ ${} = n^{-1}\sum _ {t=p+1}^{n}Y _ {t-1}^{d}e _ {t} - n^{-1/2}\bigl(n^{-3/2}\sum Y _ {t-1}^{d}X _ {t-1}^{d\prime}\bigr)\bigl(n^{-1}\sum X _ {t-1}^{d}X _ {t-1}^{d\prime}\bigr)^{-1}\bigl(n^{-1}\sum X _ {t-1}^{d}e _ {t}\bigr)$ ${} = n^{-1}\sum _ {t=p+1}^{n}Y _ {t-1}^{d}e _ {t} + o _ {p}(n^{-1/2}) \xrightarrow{d} \omega\sigma\int _ {0}^{1}U(r)\thinspace dW(r)$ jointly with (i) (expanding $Y _ {t-1}^{d}$ into adapted $Y _ {t-1}$ and $(1, t)^{\prime}$ as in `Theorem 16.11`, where $W(r) = \sigma^{-1}B _ {e}(r)$ is the *same* standard Brownian motion driving $n^{-1/2}Y _ {\lfloor nr \rfloor} = a(1)^{-1}n^{-1/2}\sum _ {i=1}^{\lfloor nr \rfloor}e _ {i} + o _ {p}(1)$ since $a(1) \gt 0$!); and (iii) $\widehat{\sigma}^{2} = \frac{1}{n-p-k _ {d}}\sum _ {t=p+1}^{n}e _ {t}^{2} + o _ {p}(1) \xrightarrow{p} \sigma^{2} \gt 0$. Forming $\mathrm{ADF} = \bigl(n^{-1}\sum\widetilde{Y} _ {t-1}e _ {t}\bigr)/\bigl[\widehat{\sigma}\bigl(n^{-2}\sum\widetilde{Y} _ {t-1}^{2}\bigr)^{1/2}\bigr]$ cancels $\omega\sigma / (\sigma\omega) = 1$ identically, yielding $\mathrm{ADF} \xrightarrow{d} \xi = (\int _ {0}^{1}U\thinspace dW)/(\int _ {0}^{1}U^{2})^{1/2}$. Because $\xi$ has a continuous CDF on $ℝ$, Portmanteau gives $\lim _ {n \to \infty}ℙ(\mathrm{ADF} \lt Z _ {\alpha}) = ℙ(\xi \le Z _ {\alpha}) = \alpha$. In Case 3, any true drift $\mu _ {0}$ in $\Delta Y _ {t}$ is absorbed by $(1, t)^{\prime}$, whereas Case 2 requires zero drift in levels ($𝔼[\Delta Y _ {t}] = 0$). Finally, Said and Dickey (1984, Theorem 5.1) prove that the exact same pivotal limit $\xi$ holds for general invertible $\mathop{\mathrm{ARMA}}\nolimits(p _ {0}, q _ {0})$ differences when $p = p _ {n} \to \infty$ satisfies $p _ {n}^{3}/n \to 0$.

**Note.** Here $W(r)$ denotes standard scalar Brownian motion; note that $a(1)$ cancels between the numerator and standard error of the ADF t-ratio so $\xi$ is pivotal. Section 16.13 Testing for a Unit Root. Source passage: Ch_16/Ch_16.md, lines 661-673; manuscript p. 567.

**Note (references).** (1) Said, Said E. and David A. Dickey (1984): “Testing for unit roots in autoregressive-moving average models of unknown order,” *Biometrika*, 71, 599-607. · [DOI 10.1093/biomet/71.3.599](https://doi.org/10.1093/biomet/71.3.599)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/AugmentedDickeyFullerTheorem.lean#L471-L484)
