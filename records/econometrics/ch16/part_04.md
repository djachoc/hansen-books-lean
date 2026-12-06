[Econometrics: records](../README.md) / [`ch16`](../ch16.md) / part 4 of 8

### Theorem 16.12

**Depends on:** Definition (16.2 uniform metric), Theorem 14.9

**Regime.** Non-stationary process $X _ t$ satisfying $X _ n(r) = D _ n^{-1} X _ {\lfloor nr \rfloor} \xrightarrow{d} X(r)$ with $X(r)$ almost surely continuous, and mean-zero strictly stationary ergodic $u _ t$ with $𝔼\vert u _ t\vert \lt \infty$.

**Delivers.** Convergence in probability $C _ n = n^{-1} D _ n^{-1} \sum _ {t=1}^n X _ t u _ t \xrightarrow{p} 0$ of the scaled sample covariance between integrated and stationary zero-mean processes.

**Statement.**
**Theorem 16.12** Assume that $X _ {n}(r)=D _ {n}^{-1} X _ {\lfloor n r\rfloor} \xrightarrow[d]{ } X(r)$ where $X(r)$ is almost surely continuous. Assume $u _ {t}$ is mean zero, strictly stationary, ergodic, and $𝔼\left\vert u _ {t}\right\vert\lt\infty$. Then $C _ {n} \xrightarrow[p]{ } 0$ as $n \rightarrow \infty$.

**Proof.**
Pick ${\eta\gt0}$ and ${\epsilon\gt0}$. Pick $\delta$ such that

$$
    ℙ\left(\sup _ {\vert r-s\vert \leq \delta}\vert X(r)-X(s)\vert\gt\epsilon\right) \leq \eta \qquad (16.27)
$$

which is possible since $X(r)$ is almost surely continuous. Set $N=\lfloor 1 / \delta\rfloor$ and $t _ {k}=k n / N$. Write $X _ {n t}=$ $D _ {n}^{-1} X _ {t}$. Then

$$
    C _ {n}=\frac{1}{n} \sum _ {k=0}^{N} \sum _ {t=t _ {k}}^{t _ {k+1}-1} X _ {n t} u _ {t}=\frac{1}{n} \sum _ {k=0}^{N} X _ {n, t _ {k}} \sum _ {t=t _ {k}}^{t _ {k+1}-1} u _ {t}+\frac{1}{n} \sum _ {k=0}^{N} \sum _ {t=t _ {k}}^{t _ {k+1}-1}\left(X _ {n t}-X _ {n, t _ {k}}\right) u _ {t}
$$

and

$$
    \left\vert C _ {n}\right\vert \leq \sup _ {0 \leq r \leq 1}\left\vert X _ {n}(r)\right\vert A _ {n}+\sup _ {\vert r-s\vert \leq \delta}\left\vert X _ {n}(r)-X _ {n}(s)\right\vert B _ {n}
$$

where

$$
    \begin{aligned}
    & A _ {n}=\frac{N}{n} \max _ {k \leq N}\left\vert\sum _ {t=t _ {k}}^{t _ {k+1}-1} u _ {t}\right\vert \cr
    & B _ {n}=\frac{1}{n} \sum _ {t=1}^{n}\left\vert u _ {t}\right\vert .
    \end{aligned}
$$

Since $X _ {n} \xrightarrow[d]{ } X$ and $X$ is continuous,

$$
    \sup _ {0 \leq r \leq 1}\left\vert X _ {n}(r)\right\vert \xrightarrow[d]{ } \sup _ {0 \leq r \leq 1}\vert X(r)\vert\lt\infty
$$

almost surely. Thus $\sup _ {0 \leq r \leq 1}\left\vert X _ {n}(r)\right\vert=O _ {p}(1)$. Since $X _ {n} \xrightarrow[d]{ } X$,

$$
    \sup _ {\vert r-s\vert \leq \delta}\left\vert X _ {n}(r)-X _ {n}(s)\right\vert \underset{d}{\longrightarrow} \sup _ {\vert r-s\vert \leq \delta}\vert X(r)-X(s)\vert \leq \epsilon
$$

where the inequality holds with probability exceeding $1-\eta$ by (16.27). Thus for sufficiently large $n$ the left hand side is bounded by ${2 \epsilon}$ with the same probability, and hence is $o _ {p}(1)$.

For fixed $N, A _ {n} \xrightarrow[p]{ } 0$ by the ergodic theorem. The assumption that $𝔼\left\vert u _ {t}\right\vert\lt\infty$ implies that $B _ {n}=O _ {p}(1)$. Together, we have shown that

$$
    \left\vert C _ {n}\right\vert \leq O _ {p}(1) o _ {p}(1)+o _ {p}(1) O _ {p}(1)=o _ {p}(1)
$$

as stated.

**Note (addendum).** Mathematical completion: For vector-valued $X _ {t} \in ℝ^{k}$ and $u _ {t} \in ℝ^{m}$ with nonsingular scaling matrix $D _ {n} \in ℝ^{k \times k}$, $C _ {n} := n^{-1}D _ {n}^{-1}\sum _ {t=1}^{n}X _ {t}u _ {t}^{\prime} \in ℝ^{k \times m}$ requires three minor refinements in the printed proof for Lean-4 formalization: (1) *Integer grid indices*: Because $k n/N$ need not be an integer, set $t _ {k} := \lfloor kn/N \rfloor$ for $k = 0, \dots, N - 1$ and $t _ {N} := n + 1$ with $t _ {0} := 1$ (summing $k = 0, \dots, N - 1$ rather than $0, \dots, N$ so every $t \in \lbrace1, \dots, n\rbrace$ appears once and $\vert t/n - t _ {k}/n\vert \le \frac{1}{N} + \frac{1}{n} \le 2\delta$ after choosing a fixed $N$ with $1/N\le\delta$ and taking $n\ge1/\delta$). The printed choice $N=\lfloor1/\delta\rfloor$ alone does not justify this bound: $\delta=2/5$, $N=2$, $n=3$ give $1/N+1/n=5/6\gt4/5$. (2) *Portmanteau upper-semicontinuity for the oscillation modulus*: Writing $w _ {\delta}(\nu) := \sup _ {\vert r-s\vert \le 2\delta}\Vert\nu(r) - \nu(s)\Vert$, $w _ {\delta}$ is ${2}$-Lipschitz with respect to the uniform metric $\rho(\nu _ {1}, \nu _ {2}) := \sup _ {0 \le r \le 1}\Vert\nu _ {1}(r) - \nu _ {2}(r)\Vert$, and $\lbrace w _ {\delta}(\nu) \ge 2\epsilon\rbrace$ is closed in $\ell^{\infty}$, so Portmanteau gives $\limsup _ {n \to \infty}ℙ^{\ast}(w _ {\delta}(X _ {n}) \ge 2\epsilon) \le ℙ(w _ {\delta}(X) \ge 2\epsilon) \le \eta$. (3) *Block ergodic limit*: For each fixed $k \in \lbrace0, \dots, N - 1\rbrace$, $\frac{1}{n}\sum _ {t=t _ {k}}^{t _ {k+1}-1}u _ {t} = \frac{t _ {k+1}-1}{n}\bigl(\frac{1}{t _ {k+1}-1}\sum _ {t=1}^{t _ {k+1}-1}u _ {t}\bigr) - \frac{t _ {k}-1}{n}\bigl(\frac{1}{\max(1, t _ {k}-1)}\sum _ {t=1}^{t _ {k}-1}u _ {t}\bigr) \xrightarrow{p} \frac{k+1}{N}𝔼[u _ {1}] - \frac{k}{N}𝔼[u _ {1}] = 0$ by `Theorem 14.9`, so the finite maximum $A _ {n} = N\max _ {0 \le k \lt N}\Vert n^{-1}\sum _ {t=t _ {k}}^{t _ {k+1}-1}u _ {t}\Vert \xrightarrow{p} 0$. Note the zero-mean hypothesis $𝔼[u _ {t}] = 0$ is sharp: if $𝔼[u _ {t}] = \mu \ne 0$, decomposing $u _ {t} = \mu + (u _ {t} - \mu)$ gives $C _ {n} \xrightarrow{d} (\int _ {0}^{1}X(r)\thinspace dr)\mu^{\prime}$. The limit can be nonzero, for example for a nonzero constant scalar path $X$ and a nonzero constant scalar $u _ t$. It can also vanish despite ${\mu\ne0}$, for example if $X$ is the zero path.

**Note.** Section 16.11 Sample Covariances of Integrated and Stationary Processes. Source passage: Ch_16/Ch_16.md, lines 557-557; proof lines 1468-1515; manuscript p. 564.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/StationaryCrossProduct.lean#L395-L425)

---

### Definition (16.12 unit root AR(p) reparameterization)

**Depends on:** none

**Statement.**
Assume that $Y _ {t}$ satisfies $a(\mathrm{\nobreakspace L}) \Delta Y _ {t}=e _ {t}$ where $a(z)$ is a $p-1$ order invertible lag polynomial and $e _ {t}$ is a stationary MDS with finite variance $\sigma^{2}$. Then $Y _ {t}$ can be written as the AR(p) process

$$
    Y _ {t}=a _ {1} Y _ {t-1}+\cdots+a _ {p} Y _ {t-p}+e _ {t} \qquad (16.6)
$$

where the coefficients satisfy $a _ {1}+\cdots+a _ {p}=1$. Let $\widehat{a}$ be the least squares estimator of $a=\left(a _ {1}, \ldots, a _ {p}\right)$. We now describe its sampling distribution.

Let $B$ be the $p \times p$ matrix which transforms $\left(Y _ {t-1}, \ldots, Y _ {t-p}\right)$ to $\left(Y _ {t-1}, \Delta Y _ {t-1}, \ldots, \Delta Y _ {t-p+1}\right)$, for example when $p=3$ then

$$
    B=\left[\begin{array}{ccc}1 & 0 & 0 \cr 1 & -1 & 0 \cr 0 & 1 & -1\end{array}\right] .
$$

Make the partition $B^{-1 \prime} a=(\rho, \beta)$ where $\rho \in ℝ$ and $\beta \in ℝ^{p-1}$. Then the AR(p) model can be written as

$$
    Y _ {t}=\rho Y _ {t-1}+\beta^{\prime} X _ {t-1}+e _ {t} \qquad (16.7)
$$

where $X _ {t-1}=\left(\Delta Y _ {t-1}, \ldots, \Delta Y _ {t-p+1}\right)$. The leading coefficient is $\rho=a _ {1}+\cdots+a _ {p}=1$. This transformation separates the regressors into the unit root component $Y _ {t-1}$ and the stationary component $X _ {t-1}$.

**Note (addendum).** Mathematical completion: For general order $p \ge 1$, let $Z _ {t-1} := (Y _ {t-1}, Y _ {t-2}, \dots, Y _ {t-p})^{\prime} \in ℝ^{p}$ and $W _ {t-1} := (Y _ {t-1}, \Delta Y _ {t-1}, \dots, \Delta Y _ {t-p+1})^{\prime} \in ℝ^{p}$ (for $p = 1$, $X _ {t-1}$ is empty and $B = [1]$). The $p \times p$ lower-bidiagonal matrix $B$ with entries $B _ {1,1} = 1$, $B _ {i,i-1} = 1$ and $B _ {i,i} = -1$ for $2 \le i \le p$, and ${0}$ elsewhere satisfies $W _ {t-1} = B Z _ {t-1}$ and $\det(B) = (-1)^{p-1} \ne 0$. Its inverse is the lower-triangular matrix $(B^{-1}) _ {i,1} = 1$ ($1 \le i \le p$), $(B^{-1}) _ {i,j} = -1$ ($2 \le j \le i \le p$), and ${0}$ for $j \gt i$, so its inverse transpose $B^{-1\prime}$ is upper-triangular with first row $(1, 1, \dots, 1)$ and $k$-th row $(0, \dots, 0, -1, \dots, -1)$ starting at column $k$ ($2 \le k \le p$). Consequently $Z _ {t-1}^{\prime}a = (BZ _ {t-1})^{\prime}(B^{-1\prime}a) = W _ {t-1}^{\prime}(\rho, \beta^{\prime})^{\prime}$ holds identically with exact closed-form coefficients $\rho = \sum _ {j=1}^{p}a _ {j}$ and $\beta _ {k} = -\sum _ {j=k+1}^{p}a _ {j}$ ($k = 1, \dots, p - 1$), and $a = B^{\prime}(\rho, \beta^{\prime})^{\prime}$. Expanding $a(\mathrm{L})\Delta Y _ {t} = (1 - \sum _ {k=1}^{p-1}\beta _ {k}\mathrm{L}^{k})(Y _ {t} - Y _ {t-1}) = e _ {t}$ shows directly that $a(z) = 1 - \sum _ {k=1}^{p-1}\beta _ {k}z^{k}$ and $1 - \sum _ {j=1}^{p}a _ {j}z^{j} = (1 - z)a(z) + (1 - \rho)z$, so $\rho = 1$ if and only if $1 - \sum _ {j=1}^{p}a _ {j}z^{j}$ has a root at $z = 1$, and $a(1) = 1 - \sum _ {k=1}^{p-1}\beta _ {k} \gt 0$ because real-coefficient $a(z)$ satisfies $a(0) = 1 \gt 0$ and has no roots on $[0, 1]$ by invertibility.

**Note.** Defines the unit-root levels AR(p) model $Y _ t = a _ 1 Y _ {t-1} + \dots + a _ p Y _ {t-p} + e _ t$ (16.6) with $a _ 1 + \dots + a _ p = 1$ and its nonsingular linear reparameterization $Y _ t = \rho Y _ {t-1} + \beta' X _ {t-1} + e _ t$ (16.7) separating the unit-root regressor $Y _ {t-1}$ ($\rho = a _ 1 + \dots + a _ p = 1$) from the stationary lagged differences $X _ {t-1} = (\Delta Y _ {t-1}, \dots, \Delta Y _ {t-p+1})$. Section 16.12 AR(p) Models with a Unit Root. Source passage: Ch_16/Ch_16.md, lines 563-577; manuscript p. 565.

---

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

---

### Result (16.12 asymptotic normality of levels AR(p) estimator)

**Depends on:** Definition (16.12 unit root AR(p) reparameterization), Theorem 16.13

**Regime.** Unit root AR(p) model (16.6) under the assumptions of Theorem 16.13 with $p \geq 2$.

**Delivers.** Degenerate $\text{rank-}(p-1)$ asymptotic normal distribution $\sqrt{n}(\widehat{a} - a) \xrightarrow{d} \mathrm{N}(0, 𝑮V𝑮')$ (16.9) for the levels AR(p) OLS estimator, justifying standard normal inference on linear combinations that exclude the sum of AR coefficients.

**Statement.**
The estimator of the representation (16.6) is the linear transformation $B^{\prime}\left(\widehat{\rho}, \widehat{\beta}^{\prime}\right)^{\prime}$, and therefore its asymptotic distribution is the transformation $B^{\prime}$ of (16.8). Since the unit root component converges at a faster $O _ {p}\left(n^{-1}\right)$ rate than the stationary component it drops out of the asymptotic distribution. We obtain

$$
    \sqrt{n}(\widehat{a}-a) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑮 V 𝑮^{\prime}\right) \qquad (16.9)
$$

where, in the $p=3$ case

$$
    𝑮=\left[\begin{array}{cc}
    1 & 0 \cr
    -1 & 1 \cr
    0 & -1
    \end{array}\right] .
$$

The asymptotic covariance matrix $𝑮 V 𝑮^{\prime}$ is deficient with rank $p-1$. Hence this is only a partial characterization of the asymptotic distribution; equation (16.8) is a complete first-order characterization. The implication of (16.9) is that individual coefficient estimators and standard errors of (16.6) have conventional asymptotic interpretations. This extends to conventional hypothesis tests which do not include the sum of the coefficients. For most purposes (except testing the unit root hypothesis) this means that asymptotic inference on the coefficients of (16.6) can be based on the conventional normal approximation and can ignore the possible presence of unit roots.

**Referenced equations:**

$$
    Y _ {t}=a _ {1} Y _ {t-1}+\cdots+a _ {p} Y _ {t-p}+e _ {t} \qquad (16.6)
$$

$$
    \binom{n(\widehat{\rho}-1)}{\sqrt{n}(\widehat{\beta}-\beta)} \xrightarrow[d]{ }\binom{a(1) \frac{\int _ {0}^{1} W d W}{\int _ {0}^{1} W^{2}}}{\mathrm{\nobreakspace N}(0, V)} \qquad (16.8)
$$

**Proof.** Not proved separately in source; deduced directly in the statement by applying the linear transformation $B'$ to Theorem 16.13.

**Note (addendum).** Mathematical completion (omitted proof and exact rank-deficiency characterization): For general $p \ge 2$, the levels-from-differences map $a = 𝑯(\rho, \beta^{\prime})^{\prime}$ (printed as $B^{\prime}$ in the statement) has first column $𝒉 _ {1} := (1, 0, \dots, 0)^{\prime} \in ℝ^{p}$ and remaining $p \times (p - 1)$ block $𝑮$ with entries $𝑮 _ {1,1} = 1$, $𝑮 _ {k,k} = 1$ and $𝑮 _ {k,k-1} = -1$ for $2 \le k \le p - 1$, $𝑮 _ {p,p-1} = -1$, and ${0}$ elsewhere (so $𝟏 _ {p}^{\prime}𝒉 _ {1} = 1$ and $𝟏 _ {p}^{\prime}𝑮 = 0$, where $𝟏 _ {p} = (1, \dots, 1)^{\prime} \in ℝ^{p}$). Subtracting $a = 𝒉 _ {1}\cdot 1 + 𝑮\beta$ from $\widehat{a} = 𝒉 _ {1}\widehat{\rho} + 𝑮\widehat{\beta}$ and multiplying by $\sqrt{n}$ gives $\sqrt{n}(\widehat{a} - a) = n^{-1/2}[n(\widehat{\rho} - 1)]𝒉 _ {1} + 𝑮[\sqrt{n}(\widehat{\beta} - \beta)] = o _ {p}(1) + 𝑮\sqrt{n}(\widehat{\beta} - \beta) \xrightarrow{d} \mathrm{N}(0, 𝑮V𝑮^{\prime})$ by `Theorem 16.13` and Slutsky (`Theorem 6.7`). Because $𝑮$ has full column rank $p - 1$ (its top $(p - 1) \times (p - 1)$ submatrix is unit lower bidiagonal with determinant ${1}$), if ${\Omega \gt 0}$ (e.g., $\Omega = \sigma^{2}𝑸$ under conditional homoskedasticity with $\sigma^{2} \gt 0$) then $V \gt 0$ and $\mathop{\mathrm{rank}}\nolimits(𝑮V𝑮^{\prime}) = p - 1$, with one-dimensional null space $\ker(𝑮^{\prime}) = \mathop{\mathrm{span}}\nolimits(𝟏 _ {p})$. Consequently (Sims, Stock, and Watson (1990, Theorem 1)), for any $q \times p$ linear restriction matrix $𝑹$ of rank $q \le p - 1$, $\sqrt{n}(𝑹\widehat{a} - 𝑹a) \xrightarrow{d} \mathrm{N}(0, 𝑹𝑮V𝑮^{\prime}𝑹^{\prime})$ is *non-degenerate* (so Wald/t statistics using standard OLS or Eicker–Huber–White covariance estimators have conventional $\chi _ {q}^{2}$ / $\mathrm{N}(0, 1)$ limits!) *if and only if* $𝟏 _ {p} \notin \mathop{\mathrm{col}}\nolimits(𝑹^{\prime})$—that is, no nonzero linear combination of the rows of $𝑹$ tests the sum of AR coefficients $\sum _ {j=1}^{p}a _ {j}$. For each individual lag $j \in \lbrace1, \dots, p\rbrace$ (when $p \ge 2$), the coordinate vector $e _ {j}$ is not proportional to $𝟏 _ {p}$, so every individual $t$-statistic has a standard $\mathrm{N}(0, 1)$ limit; conversely, for $𝑹 = 𝟏 _ {p}^{\prime}$, $\sqrt{n}(𝟏 _ {p}^{\prime}\widehat{a} - 1) = n^{-1/2}[n(\widehat{\rho} - 1)] \xrightarrow{p} 0$ degenerates at $\sqrt{n}$ and requires $n$-scaling (`Theorem 16.13`). The transformation uses the stationary-causal solution convention in Theorem 16.13. Under its scalar transient example, premultiplication and postmultiplication by the nonzero map $G=(1,-1)^\prime$ preserve the difference between the date-zero and forward-sample covariance. The covariance may be singular under finite fourth moments. For example, let $A _ t$ be i.i.d. $\text{Bernoulli}(1/2)$ and $S _ t$ be independent i.i.d. symmetric random signs. Then $e _ t=S _ t A _ t(1-A _ {t-1})$ is a bounded stationary ergodic martingale difference, and $e _ t e _ {t-1}=0$ identically. For the first-order difference regression at the true coefficient zero, this makes the lagged score variance zero. Positive definiteness requires the additional score covariance rank condition.

**Note.** Section 16.12 AR(p) Models with a Unit Root. Source passage: Ch_16/Ch_16.md, lines 629-645; manuscript p. 566.

**Note (references).** (1) Sims, C. A., Stock, J. H., and Watson, M. W. (1990), "Inference in Linear Time Series Models with Some Unit Roots", Econometrica 58(1), 113-144. · [DOI 10.2307/2938337](https://doi.org/10.2307/2938337)

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_METRICS/Ch16/ADFLevelsResult.lean#L85-L109). Added: the differenced series is the stationary solution of its recursion. For the statements on rank and on restrictions, also: the short-run covariance is positive definite and the restriction matrix has full row rank.

---

### Definition (16.13 Augmented Dickey-Fuller statistic)

**Depends on:** Definition (16.12 unit root AR(p) reparameterization)

**Statement.**
The asymptotic properties of the time series process change discontinuously at the unit root $\rho=$ $a _ {1}+\cdots+a _ {p}=1$. It is therefore of standard interest to test the hypothesis of a unit root. We typically express this as the test of $ℍ _ {0}: \rho=1$ against $ℍ _ {1}: \rho\lt1$. We typically view the test as one-sided as we are interested in the alternative hypothesis that the series is stationary (not that it is explosive).

The test for $ℍ _ {0}$ vs. $ℍ _ {1}$ is the t-statistic for $a _ {1}+\cdots+a _ {p}=1$ in the AR(p) model (16.6). This is identical to the t-statistic for $\rho=1$ in reparameterized form (16.7). Since the latter is a simple t-ratio this is the most convenient implementation. It is typically called the **Augmented Dickey-Fuller** statistic. It equals

$$
    \mathrm{ADF}=\frac{\widehat{\rho}-1}{s(\widehat{\rho})}
$$

where $s(\widehat{\rho})$ is a standard error for $\widehat{\rho}$. This t-ratio is typically calculated using a classical (homoskedastic) standard error, perhaps for historical reasons, and perhaps because the asymptotic distribution of ADF is invariant to conditional heteroskedasticity. The statistic is called the ADF statistic when the estimated model is an AR(p) model with $p\gt1$; it is typically called the Dickey-Fuller statistic if the estimated model is an AR(1).

**Referenced equations:**

$$
    Y _ {t}=a _ {1} Y _ {t-1}+\cdots+a _ {p} Y _ {t-p}+e _ {t} \qquad (16.6)
$$

$$
    Y _ {t}=\rho Y _ {t-1}+\beta^{\prime} X _ {t-1}+e _ {t} \qquad (16.7)
$$

**Note (addendum).** Mathematical completion: Because (16.7) is obtained from (16.6) by the invertible linear regressor transformation $W _ {t-1} = B^{\prime}Z _ {t-1}$ (augmented identically by deterministic regressors $d _ {t} \in \lbrace\emptyset, 1, (1, t)^{\prime}\rbrace$), OLS fitted values, residuals $\widehat{e} _ {t}$ ($t = p + 1, \dots, n$), residual variance $\widehat{\sigma}^{2} = \frac{1}{n - p - k _ {d}}\sum _ {t=p+1}^{n}\widehat{e} _ {t}^{2}$ ($k _ {d} = \dim(d _ {t}) \in \lbrace0, 1, 2\rbrace$), and the linear combination $\widehat{\rho} = \sum _ {j=1}^{p}\widehat{a} _ {j}$ together with its classical homoskedastic standard error $s(\widehat{\rho}) = \widehat{\sigma}\bigl[\bigl(\sum _ {t=p+1}^{n}\widetilde{Y} _ {t-1}^{2}\bigr)^{-1}\bigr]^{1/2}$ (where $\widetilde{Y} _ {t-1}$ is the sample projection residual of $Y _ {t-1}$ orthogonal to $(X _ {t-1}^{\prime}, d _ {t}^{\prime})^{\prime}$ by `Theorem 3.5`) are algebraically identical in (16.6) and (16.7) whenever the regressor Gram matrix is nonsingular ($n \gt 2p + k _ {d}$ and $\sigma^{2} \gt 0$ ensure nonsingularity w.p.a. 1). Notice that the alternative $ℍ _ {1} : \rho \lt 1$ is necessary for stationarity of (16.6) (since $1 - \sum _ {j=1}^{p}a _ {j} = 1 - \rho \gt 0$ is required for $1 - \sum _ {j=1}^{p}a _ {j}z^{j} \ne 0$ on $[0, 1]$), though full causal stationarity under $ℍ _ {1}$ requires all $p$ roots of $1 - \sum _ {j=1}^{p}a _ {j}z^{j} = 0$ to lie strictly outside the unit circle $\vert z\vert \le 1$.

**Note.** Defines the left-tailed unit root hypothesis test $ℍ _ 0: \rho = 1$ against $ℍ _ 1: \rho \lt 1$ and the Augmented Dickey-Fuller t-statistic $\mathrm{ADF} = (\widehat{\rho} - 1) / s(\widehat{\rho})$ computed with the classical homoskedastic standard error in regression (16.7) (with or without deterministic trend terms). Section 16.13 Testing for a Unit Root. Source passage: Ch_16/Ch_16.md, lines 649-657; manuscript p. 566-567.

---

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

---

[Previous part](part_03.md) · [Next part](part_05.md)
