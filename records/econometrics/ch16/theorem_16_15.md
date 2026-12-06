[Econometrics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.15

**Depends on:** Assumption 16.1, Definition (16.7 demeaned and detrended Brownian motions and Brownian bridge), Definition (16.14 local level model and KPSS statistics)

**Regime.** Stationary (for $\mathrm{KPSS} _ 1$) or trend-stationary (for $\mathrm{KPSS} _ 2$) series whose demeaned or detrended component satisfies short-memory stationarity with positive long-run variance and consistent Newey-West estimator.

**Delivers.** Null asymptotic distributions $\mathrm{KPSS} _ 1 \xrightarrow{d} \int _ 0^1 V(r)^2 dr$ (integrated squared Brownian bridge) and $\mathrm{KPSS} _ 2 \xrightarrow{d} \int _ 0^1 V _ 2(r)^2 dr$ (integrated squared second-level Brownian bridge).

**Statement.**
**Theorem 16.15** If $Y _ {t}$ follows Assumption 16.1 then

$$
    \mathrm{KPSS} _ {1} \underset{d}{\longrightarrow} \int _ {0}^{1} V^{2}
$$

and

$$
    \mathrm{KPSS} _ {2} \underset{d}{\rightarrow} \int _ {0}^{1} V _ {2}^{2}
$$

where $V(r)=W(r)-r W(1)$ is a Brownian bridge, and $V _ {2}(r)=W(r)-$ $\left(\int _ {0}^{r} X(s) d s\right)^{\prime}\left(\int _ {0}^{1} X X^{\prime}\right)^{\prime} \int _ {0}^{1} X d W$ with $X(s)=(1, s)^{\prime}$.

**Proof.** Not proved in source.

**Note (printed slip).** In the formula for $V _ 2(r)$, the middle matrix factor prints $(\int _ 0^1 X X')'$ with a transpose prime instead of an inverse; read $(\int _ 0^1 X X')^{-1}$.

**Note (addendum).** The statement opens 'If $Y _ t$ follows Assumption 16.1', whereas Assumption 16.1 imposes short-memory stationarity on the first difference $\Delta Y _ t$ (making $Y _ t$ a unit root process under the alternative rather than stationary under the null). Theorem 16.15 gives the null asymptotic distributions under $ℍ _ 0: \sigma _ u^2 = 0$, which require the stationary component $e _ t$ in the local level model for $Y _ t$ (rather than $\Delta Y _ t$) to satisfy the short-memory condition of Assumption 16.1.

**Note (addendum).** Mathematical completion (omitted proof of KPSS null limit distributions): As noted in the addendum, `Theorem 16.15` states the *null* ($ℍ _ {0} : \sigma _ {u}^{2} = 0$) asymptotic distributions, so the short-memory linear-process condition of `Assumption 16.1` (or the $\alpha$-mixing conditions of `Theorem 16.4` and Newey–West consistency `Theorem 14.34`) must hold for the *stationary error* $e _ {t}$ *itself*—not $\Delta Y _ {t}$—in $Y _ {t} = \mu + e _ {t}$ (for $\mathrm{KPSS} _ {1}$) or $Y _ {t} = \mu + \beta t + e _ {t}$ (for $\mathrm{KPSS} _ {2}$), together with strictly positive long-run variance $\omega^{2} := \sum _ {\ell=-\infty}^{\infty}𝔼[e _ {t}e _ {t-\ell}] \gt 0$ and bandwidth rate $M = M _ {n} \to \infty$ with $M _ {n}/n^{1/2} \to 0$ (or $M _ {n}/n^{1/3} \to 0$ under `Theorem 14.34`; see Kwiatkowski, Phillips, Schmidt, and Shin (1992, Theorem 1)). Proof: Define the partial-sum process $S _ {n}^{e}(r) := n^{-1/2}\sum _ {t=1}^{\lfloor nr \rfloor}e _ {t} \xrightarrow{d} \omega W(r)$ in $\ell^{\infty}([0, 1])$ (`Theorem 16.3` or `Theorem 16.4`). (1) $\mathrm{KPSS} _ {1}$ *(intercept)*: Since $\widehat{e} _ {t} = e _ {t} - \bar{e} _ {n}$, its cumulative sum is $n^{-1/2}\sum _ {t=1}^{\lfloor nr \rfloor}\widehat{e} _ {t} = S _ {n}^{e}(r) - \frac{\lfloor nr \rfloor}{n}S _ {n}^{e}(1) \xrightarrow{d} \omega(W(r) - rW(1)) = \omega V(r)$ uniformly on $[0, 1]$ (`Theorem 16.5`, Part 3). By the Riemann-integral CMT, $n^{-2}\sum _ {i=1}^{n}(\sum _ {t=1}^{i}\widehat{e} _ {t})^{2} = \int _ {0}^{1}\bigl(n^{-1/2}\sum _ {t=1}^{\lfloor nr \rfloor}\widehat{e} _ {t}\bigr)^{2}\thinspace dr + O _ {p}(n^{-1}) \xrightarrow{d} \omega^{2}\int _ {0}^{1}V(r)^{2}\thinspace dr$. (2) $\mathrm{KPSS} _ {2}$ *(intercept and linear trend)*: Writing $X _ {t} = (1, t)^{\prime}$ and $D _ {n} = \mathop{\mathrm{diag}}\nolimits(1, n)$, OLS residuals satisfy $\widetilde{e} _ {t} = e _ {t} - X _ {t}^{\prime}(\sum _ {s=1}^{n}X _ {s}X _ {s}^{\prime})^{-1}\sum _ {s=1}^{n}X _ {s}e _ {s}$. Because deterministic $X(s) = (1, s)^{\prime}$ has smooth bounded variation, summation by parts (or `Theorem 16.6`) gives $D _ {n}^{-1}n^{-1/2}\sum _ {s=1}^{n}X _ {s}e _ {s} = X(1)S _ {n}^{e}(1) - \sum _ {s=1}^{n-1}(D _ {n}^{-1}(X _ {s+1} - X _ {s}))S _ {n}^{e}(s/n) \xrightarrow{d} \omega\bigl(X(1)W(1) - \int _ {0}^{1}X^{\prime}(s)W(s)\thinspace ds\bigr) = \omega\int _ {0}^{1}X(s)\thinspace dW(s)$ jointly with $S _ {n}^{e} \xrightarrow{d} \omega W$, while $D _ {n}^{-1}n^{-1}\sum _ {t=1}^{\lfloor nr \rfloor}X _ {t} \to \int _ {0}^{r}X(s)\thinspace ds = (r, r^{2}/2)^{\prime}$ uniformly in $r \in [0, 1]$. Thus $n^{-1/2}\sum _ {t=1}^{\lfloor nr \rfloor}\widetilde{e} _ {t} \xrightarrow{d} \omega\bigl[W(r) - (\int _ {0}^{r}X(s)\thinspace ds)^{\prime}(\int _ {0}^{1}XX^{\prime})^{-1}\int _ {0}^{1}X\thinspace dW\bigr] = \omega V _ {2}(r)$ uniformly on $[0, 1]$, which simplifies via $\bigl[\substack{1\cr 1/2}\mkern4mu \substack{1/2\cr 1/3}\bigr]^{-1} = \bigl[\substack{4\cr -6}\mkern4mu \substack{-6\cr 12}\bigr]$ and $\int _ {0}^{1}s\thinspace dW(s) = W(1) - \int _ {0}^{1}W(s)\thinspace ds$ to the explicit formula $V _ {2}(r) = W(r) + (2r - 3r^{2})W(1) + (-6r + 6r^{2})\int _ {0}^{1}W(s)\thinspace ds$ (Kwiatkowski, Phillips, Schmidt, and Shin (1992, Equation (17))). Combining with $\widehat{\omega}^{2} \xrightarrow{p} \omega^{2} \gt 0$ and $\widetilde{\omega}^{2} \xrightarrow{p} \omega^{2} \gt 0$ (an additional assumption: `Theorem 14.34` gives it only under its stronger conditions, $𝔼\vert e _ t\vert^{r} \lt \infty$ for some $r \gt 8$, $\sum _ {\ell}\alpha(\ell)^{1/2 - 4/r} \lt \infty$ and $M^{3}/n = O(1)$, which neither `Assumption 16.1` nor the conditions of `Theorem 16.4` imply; under them, since $\widehat{\mu} - \mu = O _ {p}(n^{-1/2})$ and $D _ {n}(\widetilde{\theta} - \theta) = O _ {p}(n^{-1/2})$ contribute $O _ {p}(M _ {n}/n) = o _ {p}(1)$ to the Bartlett sum) cancels $\omega^{2}$ by Slutsky! Under the unit-root alternative $ℍ _ {1} : \sigma _ {u}^{2} \gt 0$, $n^{-2}\sum _ {i=1}^{n}(\sum _ {t=1}^{i}\widehat{e} _ {t})^{2} = O _ {p}(n^{2})$ while $\widehat{\omega}^{2} = O _ {p}(M _ {n}n)$, so $\mathrm{KPSS} _ {1}, \mathrm{KPSS} _ {2} = O _ {p}(n/M _ {n}) \xrightarrow{p} +\infty$ whenever $M _ {n}/n \to 0$ (Kwiatkowski, Phillips, Schmidt, and Shin (1992, Theorem 2)).

**Note.** The commentary names $V _ 2(r)$ a Second-level Brownian Bridge. Section 16.14 KPSS Stationarity Test. Source passage: Ch_16/Ch_16.md, lines 787-799; manuscript p. 571.

**Note (references).** (1) Kwiatkowski, Denis, Peter C. B. Phillips, Peter Schmidt, and Yongcheol Shin (1992): “Testing the null hypothesis of stationarity against the alternative of a unit root,” *Journal of Econometrics*, 54, 159-178. · [DOI 10.1016/0304-4076(92)90104-y](https://doi.org/10.1016/0304-4076%2892%2990104-y)

**Note (machine verification):** [Partial Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/KPSSUnderNull.lean#L188-L293). Proved: the limit of the statistic with an intercept. Not proved: the limit of the statistic with a trend, whose proof takes as given that its variance estimator approaches the one with an intercept. Also: [`theorem_16_15_intercept_of_mixing_hac`](../../../lean/Hansen_METRICS/Ch16/KPSSUnderNull.lean#L296-L399), [`theorem_16_15`](../../../lean/Hansen_METRICS/Ch16/KPSSUnderNull.lean#L147-L185)
