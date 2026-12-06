[Econometrics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.13

**Depends on:** Theorem 16.4, Theorem 16.6, Theorem 16.12, Definition (16.12 unit root AR(p) reparameterization), Theorem 14.9, Theorem 14.11

**Regime.** Unit root AR(p) process $a(\mathrm{L})\Delta Y _ t = e _ t$ with invertible $(p-1)$-order lag polynomial $a(z)$ and stationary MDS $(e _ t, ℱ _ t)$ with finite variance $\sigma^2$.

**Delivers.** Joint asymptotic distribution (16.8) of OLS in (16.7): $n(\widehat{\rho} - 1) \xrightarrow{d} a(1)(\int _ 0^1 W dW)/(\int _ 0^1 W^2)$ and $\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑸^{-1}\Omega 𝑸^{-1})$, with asymptotic block-diagonality.

**Statement.**
**Theorem 16.13** Assume that $Y _ {t}$ satisfies $a(\mathrm{\nobreakspace L}) \Delta Y _ {t}=e _ {t}$ where $a(z)$ is a $p-1$ order invertible lag polynomial and $\left(e _ {t}, \Im _ {t}\right)$ is a stationary MDS with finite variance $\sigma^{2}$. Then

$$
    \binom{n(\widehat{\rho}-1)}{\sqrt{n}(\widehat{\beta}-\beta)} \xrightarrow[d]{ }\binom{a(1) \frac{\int _ {0}^{1} W d W}{\int _ {0}^{1} W^{2}}}{\mathrm{\nobreakspace N}(0, V)} \qquad (16.8)
$$

where $V=𝑸^{-1} \Omega 𝑸^{-1}$.

**Referenced equations:**

$$
    Y _ {t}=a _ {1} Y _ {t-1}+\cdots+a _ {p} Y _ {t-p}+e _ {t} \qquad (16.6)
$$

$$
    Y _ {t}=\rho Y _ {t-1}+\beta^{\prime} X _ {t-1}+e _ {t} \qquad (16.7)
$$

**Proof.**
Consider the least squares estimators $(\widehat{\rho}, \widehat{\beta})$. They can be written under the assumption of a unit root as

$$
    \binom{n(\widehat{\rho}-1)}{\sqrt{n}(\widehat{\beta}-\beta)}=\left(\begin{array}{cc}
    \frac{1}{n^{2}} \sum _ {t=1+p}^{n} \mkern0mu Y _ {t-1}^{2} & \frac{1}{n^{3 / 2}} \sum _ {t=1+p}^{n} Y _ {t-1} X _ {t-1}^{\prime} \cr
    \frac{1}{n^{3 / 2}} \sum _ {t=1+p}^{n} X _ {t-1} Y _ {t-1} & \frac{1}{n} \sum _ {t=1+p}^{n} X _ {t-1} X _ {t-1}^{\prime}
    \end{array}\right)^{-1}\binom{\frac{1}{n} \sum _ {t=1+p}^{n} Y _ {t-1} e _ {t}}{\frac{1}{\sqrt{n}} \sum _ {t=1+p}^{n} X _ {t-1} e _ {t}} .
$$

Theorems 16.4 and the CMT show that

$$
    \frac{1}{n^{2}} \sum _ {t=1+p}^{n} Y _ {t-1}^{2} \underset{d}{\rightarrow} \omega^{2} \int _ {0}^{1} W^{2}
$$

where $\omega^{2}$ is the long-run variance of $\Delta Y _ {t}$ which equals $\omega^{2}=\sigma^{2} / a(1)^{2}\gt0$.

Theorem 16.12 shows that

$$
    \frac{1}{n^{3 / 2}} \sum _ {t=1+p}^{n} X _ {t-1} Y _ {t-1} \underset{p}{\longrightarrow} 0 .
$$

Theorems 16.4 and 16.6 show that

$$
    \frac{1}{n} \sum _ {t=1+p}^{n} Y _ {t-1} e _ {t} \underset{d}{\longrightarrow} \omega \sigma \int _ {0}^{1} W d W .
$$

The WLLN and the CLT for stationary processes show that

$$
    \begin{aligned}
    & \frac{1}{n} \sum _ {t=1+p}^{n} X _ {t-1} X _ {t-1}^{\prime} \underset{p}{\longrightarrow} 𝑸 \cr
    & \frac{1}{\sqrt{n}} \sum _ {t=1+p}^{n} X _ {t-1} e _ {t} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Omega)
    \end{aligned}
$$

where $𝑸=𝔼\left[X _ {t-1} X _ {t-1}^{\prime}\right]$ and $\Omega=𝔼\left[X _ {t-1} X _ {t-1}^{\prime} \mkern0mu e _ {t}^{2}\right]$. Together we have established the following.

**Note (printed slip).** The statement prints the filtration symbol as Fraktur $(e _ t, \Im _ t)$; read $(e _ t, ℱ _ t)$.

**Note (printed slip).** The commentary immediately following the theorem twice prints $\widehat{a}$ for the unit-root regressor's estimator in $\text{'}(\widehat{a}, \widehat{\beta})$' and 'the coefficient $\widehat{a}$ on the unit root component'; read $\widehat{\rho}$, since $\widehat{a}$ denotes the $p$-vector of levels AR(p) estimators in (16.6).

**Note (addendum).** Mathematical completion: Four explicit hypotheses and a joint-convergence proof are needed to make `Theorem 16.13` completely rigorous in Lean 4: (1) *Strict stationarity, ergodicity, and* $\sigma^{2} \gt 0$: $(e _ {t}, ℱ _ {t})$ must be strictly stationary and ergodic with $\sigma^{2} = 𝔼[e _ {t}^{2}] \gt 0$ (and $Y _ {0}, \dots, Y _ {1-p}$ finite a.s.); Note that the proof invokes `Theorem 16.4` on $\Delta Y _ {t}$, whereas general MDS $e _ {t}$ need not be $\alpha$-mixing—use `Theorem 16.3` instead, since invertible $(p - 1)$-order $a(z)$ implies $a(z)^{-1} = \sum _ {\ell=0}^{\infty}\psi _ {\ell}z^{\ell}$ decays geometrically ($\vert\psi _ {\ell}\vert \le C(1 + \delta)^{-\ell}$), satisfying 1-summability `Assumption 16.1` with $\Theta(1) = a(1)^{-1} \gt 0$ and $\omega^{2} = \sigma^{2}/a(1)^{2} \gt 0$! (2) *Finiteness of* $\Omega = 𝔼[X _ {t-1}X _ {t-1}^{\prime}e _ {t}^{2}]$ *and positive definiteness of* $𝑸 = 𝔼[X _ {t-1}X _ {t-1}^{\prime}]$: Because $X _ {t-1} = (\Delta Y _ {t-1}, \dots, \Delta Y _ {t-p+1})^{\prime}$ is linear in $(e _ {s}) _ {s \le t-1}$, $𝔼[e _ {t}^{2}] \lt \infty$ alone does *not* ensure $𝔼[\Vert X _ {t-1}\Vert^{2}e _ {t}^{2}] \lt \infty$ under general conditional heteroskedasticity! Assume *either* $𝔼[e _ {t}^{4}] \lt \infty$ (as in `Theorem 16.16`) *or* conditional homoskedasticity $𝔼[e _ {t}^{2} \mid ℱ _ {t-1}] = \sigma^{2}$ a.s. (giving $\Omega = \sigma^{2}𝑸$ and $V = \sigma^{2}𝑸^{-1}$); for $𝑸 \gt 0$, if $c^{\prime}X _ {t-1} = 0$ a.s. for some $c \in ℝ^{p-1} \setminus \lbrace0\rbrace$, applying $a(\mathrm{L})$ gives $\sum _ {k=1}^{p-1}c _ {k}e _ {t-k} = 0$ a.s., contradicting $\mathop{\mathrm{var}}\nolimits(e _ {t}) = \sigma^{2} \gt 0$ and MDS orthogonality. (3) *Block-diagonal inversion*: Writing $\Upsilon _ {n} := \mathop{\mathrm{diag}}\nolimits(n, n^{1/2}𝑰 _ {p-1})$, the scaled Gram matrix $\Upsilon _ {n}^{-1}(\sum _ {t=p+1}^{n}W _ {t-1}W _ {t-1}^{\prime})\Upsilon _ {n}^{-1}$ has off-diagonal $n^{-3/2}\sum _ {t}Y _ {t-1}X _ {t-1}^{\prime} = o _ {p}(1)$ by `Theorem 16.12` (with $D _ {n} = \sqrt{n}$ and $u _ {t} = X _ {t-1}$) (since $𝔼[X _ {t-1}] = 0$), $(1, 1)$ block $\xrightarrow{d} \omega^{2}\int _ {0}^{1}W^{2} \gt 0$ a.s., and $(2, 2)$ block $\xrightarrow{p} 𝑸 \gt 0$. (4) *Joint convergence and asymptotic independence of the two limit blocks* (Sims, Stock, and Watson (1990, Lemma 2)): Define the joint MDS $m _ {t} := (e _ {t},\thinspace e _ {t}X _ {t-1}^{\prime})^{\prime} \in ℝ^{p}$ adapted to $ℱ _ {t}$. Under conditional homoskedasticity $𝔼[e _ {t}^{2} \mid ℱ _ {t-1}] = \sigma^{2}$, $\mathop{\mathrm{cov}}\nolimits(e _ {t}, X _ {t-1}e _ {t}) = \sigma^{2}𝔼[X _ {t-1}] = 0$, so `Theorem 16.1` gives $n^{-1/2}\sum _ {t=1}^{\lfloor nr \rfloor}m _ {t} \xrightarrow{d} (\sigma W(r),\thinspace \Omega^{1/2}\widetilde{W}(r)^{\prime})^{\prime}$ with *independent* Brownian motions $W$ and $\widetilde{W}$, making $n(\widehat{\rho} - 1)$ and $\sqrt{n}(\widehat{\beta} - \beta)$ asymptotically independent! Even under conditional heteroskedasticity where $𝔼[X _ {t-1}e _ {t}^{2}]$ may be nonzero, `Theorem 16.1` applied to $m _ {t}$ and `Theorem 16.6` still deliver joint convergence of $\bigl(n^{-2}\sum Y _ {t-1}^{2},\thinspace n^{-1}\sum Y _ {t-1}e _ {t},\thinspace n^{-1/2}\sum X _ {t-1}e _ {t}\bigr)$ to $\bigl(\omega^{2}\int _ {0}^{1}W^{2},\thinspace \omega\sigma\int _ {0}^{1}W\thinspace dW,\thinspace \mathrm{N}(0, \Omega)\bigr)$, and $(\omega\sigma)/(\omega^{2}) = \sigma/\omega = \vert a(1)\vert = a(1)$ (since $a(1) \gt 0$) yields (16.8). **Solution selection.** Select the stationary causal solution for $\Delta Y _ t$, in addition to the stated innovation and regression conditions. On a two-sided time index the recurrence alone permits a homogeneous component. With $a(z)=1-z/2$ and standard iid Gaussian innovations, let $x _ t^{s}=\sum _ {j\geq0}2^{-j}e _ {t-j}$ and $\Delta Y _ t=x _ t^{s}+c\thinspace2^{-t}$ for $c\ne0$. The date-zero lag second moment is $4/3+4c^2$, while the forward sample lag moment tends to ${4}/3$ because the added term is summable on positive dates. The resulting short-run sandwich variance computed at date zero is $1/(4/3+4c^2)$, whereas the stationary forward limit uses ${3}/4$. A uniform second-moment bound on the two-sided stable differences also selects the causal solution.

**Note.** Derived in Section 16.12 immediately preceding the theorem box using Theorems 16.4, 16.6, and 16.12 together with the stationary WLLN and MDS CLT. Section 16.12 AR(p) Models with a Unit Root. Source passage: Ch_16/Ch_16.md, lines 619-625; proof lines 579-617; manuscript p. 566.

**Note (references).** (1) Sims, C. A., Stock, J. H., and Watson, M. W. (1990), "Inference in Linear Time Series Models with Some Unit Roots", Econometrica 58(1), 113-144. · [DOI 10.2307/2938337](https://doi.org/10.2307/2938337)

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_METRICS/Ch16/ADFAsymptotics.lean#L550-L572). Added: the differenced series is the stationary solution of its recursion. The recursion alone also has solutions with a decaying transient term. Also: [`theorem_16_13_with_independence`](../../../lean/Hansen_METRICS/Ch16/ADFAsymptotics.lean#L520-L547), [`theorem_16_13_with_independence_of_orthogonal`](../../../lean/Hansen_METRICS/Ch16/ADFAsymptotics.lean#L387-L518)
