[Econometrics: records](../README.md) / [`ch15`](README.md)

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
