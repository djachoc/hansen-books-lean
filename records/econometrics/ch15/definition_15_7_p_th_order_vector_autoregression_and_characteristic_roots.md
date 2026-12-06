[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.7 p-th order vector autoregression and characteristic roots)

**Depends on:** Definition (15.2 vector autoregressive model), Definition 15.1

**Statement.**
The **p**$^{t h}$**-order vector autoregressive process**, denoted **VAR(p)**, is

$$
    Y _ {t}=a _ {0}+𝑨 _ {1} Y _ {t-1}+\cdots+𝑨 _ {p} Y _ {t-p}+e _ {t}
$$

where $e _ {t}$ is a strictly stationary and ergodic white noise process.

We can write the model using the lag operator notation as

$$
    𝑨(\mathrm{L}) Y _ {t}=a _ {0}+e _ {t}
$$

where

$$
    𝑨(z)=𝑰 _ {m}-𝑨 _ {1} z-\cdots-𝑨 _ {p} z^{p} .
$$

The condition for stationarity of the system can be expressed as a restriction on the roots of the determinantal equation of the autoregressive polynomial. Recall, a **root** $r$ of $\mathop{\mathrm{det}}\nolimits(𝑨(z))$ is a solution to $\mathop{\mathrm{det}}\nolimits(𝑨(r))=0$.

**Note (addendum).** Mathematical completion: Here $\det 𝑨(z) = \det(𝑰 _ m - 𝑨 _ 1 z - \dots - 𝑨 _ p z^p)$ is a scalar polynomial in $z \in ℂ$ of degree $d \le mp$ with constant term $\det 𝑨(0) = \det(𝑰 _ m) = 1$ (so $z = 0$ is never a root, and $d \lt mp$ occurs whenever $\det 𝑨 _ p = 0$, e.g., when some equations have shorter lag length). Regarding dynamic cross-variable links (`Definition (14.44 Granger causality)`), partition $Y _ t = (Y _ {1t}^{\prime}, Y _ {2t}^{\prime})^{\prime}$ into blocks of sizes $m _ 1 + m _ 2 = m$: in a stationary $\mathop{\mathrm{VAR}}\nolimits(p)$ with nonsingular innovation covariance ${\Sigma \gt 0}$, $Y _ {2t}$ fails to Granger-cause $Y _ {1t}$ one step ahead in linear MSE if and only if the upper-right lag blocks satisfy $𝑨 _ {12,\ell} = 𝟎 _ {m _ 1 \times m _ 2}$ for all $\ell = 1, \dots, p$ (Lütkepohl (2005, Corollary 2.2.1)), which in this two-block partition is also equivalent to $h$-step non-causality for all $h \ge 1$ and to $\Theta _ {12,h} = 𝟎$ for all $h \ge 1$ (Lütkepohl (2005, Proposition 2.2)). By contrast, when $Y _ t = (Y _ {1t}^{\prime}, Y _ {2t}^{\prime}, Y _ {3t}^{\prime})^{\prime}$ has three or more blocks ($m \ge 3$), ${1}$-step non-causality $𝑨 _ {12,\ell} = 𝟎$ ($\ell = 1, \dots, p$) does *not* prevent $Y _ {2t}$ from Granger-causing $Y _ {1t}$ at horizon $h \ge 2$ via indirect channels $Y _ {2,t-1} \to Y _ {3t} \to Y _ {1,t+1}$ ($𝑨 _ {13,1}𝑨 _ {32,1} \ne 𝟎$), as proved in Dufour and Renault (1998, Proposition 4.2).

**Note.** Section 15.7 VAR(p) Model. Source passage: Ch_15/Ch_15.md, lines 240-260; manuscript p. 517.

**Note (references).** (1) Dufour, Jean-Marie and Eric Renault (1998): “Short run and long run causality in time series: Theory,” *Econometrica*, 66, 1099-1125. · [DOI 10.2307/2999631](https://doi.org/10.2307/2999631) (2) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)
