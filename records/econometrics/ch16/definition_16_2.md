[Econometrics: records](../README.md) / [`ch16`](README.md)

### Definition 16.2

**Depends on:** Definition (16.5 over-differenced process)

**Statement.**
**Definition 16.2 Order of Integration.**

1. $Y _ {t} \in ℝ$ is **Integrated of Order** 0, written $I(0)$, if $Y _ {t}$ is weakly stationary with positive long-run variance.
2. $Y _ {t} \in ℝ$ is **Integrated of Order** $d$, written $I(d)$, if $u _ {t}=\Delta^{d} Y _ {t}$ is $I(0)$.

**Note (addendum).** Mathematical completion: For weak stationarity and the long-run variance $\omega^{2} := \lim _ {n \to \infty}\mathop{\mathrm{var}}\nolimits(n^{-1/2}\sum _ {t=1}^{n}(Y _ {t} - 𝔼[Y _ {t}]))$ in Part 1 to be well-defined and finite in $ℝ$, one implicitly requires absolute autocovariance summability $\sum _ {\ell=-\infty}^{\infty}\vert\gamma _ {Y}(\ell)\vert \lt \infty$ (where $\gamma _ {Y}(\ell) = \mathop{\mathrm{cov}}\nolimits(Y _ {t}, Y _ {t-\ell}){}$)—or at minimum Cesàro convergence $\omega^{2} = \lim _ {n \to \infty}\sum _ {\ell=-(n-1)}^{n-1}(1 - \vert\ell\vert/n)\gamma _ {Y}(\ell) \in (0, \infty)$—excluding both over-differenced processes ($\omega^{2} = 0$) and fractionally integrated long-memory processes $I(d)$ with $d \in (0, 1/2)$ (which are weakly stationary yet have $\omega^{2} = +\infty$). In Part 2, for integer $d \ge 1$, $\Delta^{d} := (1 - \mathrm{L})^{d}$ satisfies $\Delta^{d}Y _ {t} = \sum _ {j=0}^{d}(-1)^{j}\binom{d}{j}Y _ {t-j}$; notice that by this recursive definition $Y _ {t}$ is $I(d)$ if and only if $\Delta Y _ {t}$ is $I(d - 1)$ (since $\Delta^{d-1}(\Delta Y _ {t}) = \Delta^{d}Y _ {t}$), and adding any polynomial of degree at most $d - 1$ in $t$ leaves $\Delta^{d}Y _ {t}$ unchanged unless deterministic trends are separately restricted.

**Note.** Defines scalar orders of integration $I(0)$ (weakly stationary with strictly positive long-run variance) and $I(d)$ ($\Delta^d Y _ t$ is $I(0){}$). Commentary notes $I(-1)$ as over-differenced stationary series whose cumulative sums are stationary. Section 16.5 Orders of Integration. Source passage: Ch_16/Ch_16.md, lines 228-231; manuscript p. 554.
