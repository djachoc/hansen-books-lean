[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.27 ARMA and ARIMA processes)

**Depends on:** Definition 14.2, Definition 14.6, Definition 14.7, Definition (14.3 differences and growth rates), Definition (14.7 ergodicity)

**Statement.**
The **autoregressive-moving-average process**, denoted **ARMA(p,q)**, is

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+\theta _ {0} e _ {t}+\theta _ {1} e _ {t-1}+\theta _ {2} e _ {t-2}+\cdots+\theta _ {q} e _ {t-q} \qquad (14.43)
$$

where $e _ {t}$ is a strictly stationary and erogodic white noise process. It can be written using lag operator notation as $\alpha(\mathrm{L}) Y _ {t}=\alpha _ {0}+\theta(\mathrm{L}) e _ {t}$.

The process $Y _ {t}$ follows an **autoregressive-integrated moving-average process**, denoted **ARIMA(p,d,q)**, if $\Delta^{d} Y _ {t}$ is ARMA(p,q). It can be written using lag operator notation as $\alpha(\mathrm{L})(1-\mathrm{L})^{d} Y _ {t}=\alpha _ {0}+\theta(\mathrm{L}) e _ {t}$.

**Note (addendum).** Mathematical completion: Two structural points are essential for Lean 4 formalization of $\mathop{\mathrm{ARMA}}\nolimits(p, q)$ and $\mathop{\mathrm{ARIMA}}\nolimits(p, d, q)$ (Brockwell and Davis (1991, Definition 3.1.2) and Brockwell and Davis (1991, Section 9.1)): (1) In $\alpha(\mathrm{L})Y _ t = \alpha _ 0 + \theta(\mathrm{L})e _ t$, canonical minimal order $(p, q)$ requires $\alpha _ p \ne 0$, $\theta _ q \ne 0$, and *coprimality* $\gcd(\alpha(z), \theta(z)) = 1$ (no common complex roots; see `Result (14.29 non-identification of MA and ARMA models)`). Also distinguish *causality* ($\alpha(z) \ne 0$ for all $\vert z\vert \le 1$, so $Y _ t = \frac{\alpha _ 0}{\alpha(1)} + \psi(\mathrm{L})e _ t$ with $\psi(z) = \theta(z)/\alpha(z) = \sum _ {j=0}^\infty \psi _ j z^j$ depending only on past/current shocks) from *invertibility* ($\theta(z) \ne 0$ for all $\vert z\vert \le 1$, so $e _ t = -\frac{\alpha _ 0}{\theta(1)} + \pi(\mathrm{L})Y _ t$ with $\pi(z) = \alpha(z)/\theta(z)$ recovering $e _ t$ from past/current $Y _ s$, Brockwell and Davis (1991, Theorem 3.1.2)). (2) For $d \ge 1$, an $\mathop{\mathrm{ARIMA}}\nolimits(p, d, q)$ process $(Y _ t) _ {t \ge 1-d}$ has stationary $d$-th difference $W _ t := (1 - \mathrm{L})^d Y _ t$ following a causal stationary $\mathop{\mathrm{ARMA}}\nolimits(p, q)$, while the level $Y _ t$ itself is non-stationary ($I(d){}$) and requires specifying $d$ initial values $(Y _ {1-d}, \dots, Y _ 0)$ to uniquely determine $(Y _ t) _ {t \ge 1}$ from $(W _ t) _ {t \ge 1}$ (e.g., for $d = 1$, $Y _ t = Y _ 0 + \sum _ {s=1}^t W _ s$ has variance growing at rate $O(t)$ when $\Omega _ W \gt 0$).

**Note.** Section 14.27 ARMA and ARIMA Processes. Source passage: Ch_14/Ch_14.md, lines 1209-1215, 1225-1225; manuscript p. 476.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)
