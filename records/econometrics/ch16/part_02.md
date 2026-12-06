[Econometrics: records](../README.md) / [`ch16`](../ch16.md) / part 2 of 8

### Definition 16.2

**Depends on:** Definition (16.5 over-differenced process)

**Statement.**
**Definition 16.2 Order of Integration.**

1. $Y _ {t} \in ℝ$ is **Integrated of Order** 0, written $I(0)$, if $Y _ {t}$ is weakly stationary with positive long-run variance.
2. $Y _ {t} \in ℝ$ is **Integrated of Order** $d$, written $I(d)$, if $u _ {t}=\Delta^{d} Y _ {t}$ is $I(0)$.

**Note (addendum).** Mathematical completion: For weak stationarity and the long-run variance $\omega^{2} := \lim _ {n \to \infty}\mathop{\mathrm{var}}\nolimits(n^{-1/2}\sum _ {t=1}^{n}(Y _ {t} - 𝔼[Y _ {t}]))$ in Part 1 to be well-defined and finite in $ℝ$, one implicitly requires absolute autocovariance summability $\sum _ {\ell=-\infty}^{\infty}\vert\gamma _ {Y}(\ell)\vert \lt \infty$ (where $\gamma _ {Y}(\ell) = \mathop{\mathrm{cov}}\nolimits(Y _ {t}, Y _ {t-\ell}){}$)—or at minimum Cesàro convergence $\omega^{2} = \lim _ {n \to \infty}\sum _ {\ell=-(n-1)}^{n-1}(1 - \vert\ell\vert/n)\gamma _ {Y}(\ell) \in (0, \infty)$—excluding both over-differenced processes ($\omega^{2} = 0$) and fractionally integrated long-memory processes $I(d)$ with $d \in (0, 1/2)$ (which are weakly stationary yet have $\omega^{2} = +\infty$). In Part 2, for integer $d \ge 1$, $\Delta^{d} := (1 - \mathrm{L})^{d}$ satisfies $\Delta^{d}Y _ {t} = \sum _ {j=0}^{d}(-1)^{j}\binom{d}{j}Y _ {t-j}$; notice that by this recursive definition $Y _ {t}$ is $I(d)$ if and only if $\Delta Y _ {t}$ is $I(d - 1)$ (since $\Delta^{d-1}(\Delta Y _ {t}) = \Delta^{d}Y _ {t}$), and adding any polynomial of degree at most $d - 1$ in $t$ leaves $\Delta^{d}Y _ {t}$ unchanged unless deterministic trends are separately restricted.

**Note.** Defines scalar orders of integration $I(0)$ (weakly stationary with strictly positive long-run variance) and $I(d)$ ($\Delta^d Y _ t$ is $I(0){}$). Commentary notes $I(-1)$ as over-differenced stationary series whose cumulative sums are stationary. Section 16.5 Orders of Integration. Source passage: Ch_16/Ch_16.md, lines 228-231; manuscript p. 554.

---

### Result (16.5 long-run variance of ARMA differences)

**Depends on:** Definition 16.2

**Regime.** Scalar ARMA difference model $a(\mathrm{L})\Delta Y _ t = b(\mathrm{L}) e _ t$ with white noise $e _ t$ of variance $\sigma^2$ and invertible $a(z)$, and vector counterparts.

**Delivers.** Closed-form long-run variance $\omega^2 = \sigma^2 b(1)^2 / a(1)^2$ (and vector $\Omega = 𝑨(1)^{-1}\Sigma 𝑨(1)^{-1'}$), showing $Y _ t$ is $I(1)$ when $a(z)$ is invertible and $b(1) \neq 0$.

**Statement.**
The long-run variance of ARMA processes is straightforward to calculate. As we have seen, if $\Delta Y _ {t}=$ $b(\mathrm{\nobreakspace L}) e _ {t}$ where $e _ {t}$ is white noise with variance $\sigma^{2}$, then $\omega^{2}=b(1)^{2} \sigma^{2}$. Now suppose $a(\mathrm{\nobreakspace L}) \Delta Y _ {t}=e _ {t}$ where $a(z)$ is invertible. Then $b(z)=a(z)^{-1}$ and $\omega^{2}=\sigma^{2} / a(1)^{2}$. For an ARMA process $a(\mathrm{\nobreakspace L}) \Delta Y _ {t}=b(\mathrm{\nobreakspace L}) e _ {t}$ with invertible $a(z)$, then $\omega^{2}=\sigma^{2} b(1)^{2} / a(1)^{2}$. Hence, if $\Delta Y _ {t}$ satisfies the ARMA process $a(\mathrm{\nobreakspace L}) \Delta Y _ {t}=b(\mathrm{\nobreakspace L}) e _ {t}$ then $Y _ {t}$ is $I(1)$ if $a(z)$ is invertible and $b(1) \neq 0$.

Consider vector processes. The long-run covariance matrix of $\Delta Y _ {t}=\Theta(\mathrm{L}) e _ {t}$ is $\Omega=\Theta(1) \Sigma \Theta(1)^{\prime}$. The long-run covariance matrix of $𝑨(\mathrm{L}) \Delta Y _ {t}=e _ {t}$ is $\Omega=𝑨(1)^{-1} \Sigma 𝑨(1)^{-1 \prime}$. It is conventional to describe the vector $\Delta Y _ {t}$ as $I(0)$ if each element of $\Delta Y _ {t}$ is $I(0)$ but this allows its covariance matrix to be singular. To exclude the latter we introduce the following.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of ARMA long-run covariance): Let $e _ {t} \in ℝ^{m}$ be weakly stationary mean-zero white noise ($𝔼[e _ {t}] = 0$, $𝔼[e _ {t}e _ {t}^{\prime}] = \Sigma \ge 0$, $𝔼[e _ {t}e _ {s}^{\prime}] = 0$ for $t \ne s$). First, for any linear process $u _ {t} = \Psi(\mathrm{L})e _ {t} = \sum _ {j=0}^{\infty}\Psi _ {j}e _ {t-j}$ with $\sum _ {j=0}^{\infty}\Vert\Psi _ {j}\Vert \lt \infty$, $\Gamma _ {u}(\ell) := 𝔼[u _ {t}u _ {t-\ell}^{\prime}] = \sum _ {j=\max(0,\ell)}^{\infty}\Psi _ {j}\Sigma\Psi _ {j-\ell}^{\prime}$ satisfies $\sum _ {\ell=-\infty}^{\infty}\Vert\Gamma _ {u}(\ell)\Vert \le \Vert\Sigma\Vert(\sum _ {j=0}^{\infty}\Vert\Psi _ {j}\Vert)^{2} \lt \infty$, so Fubini's theorem yields $\Omega = \sum _ {\ell=-\infty}^{\infty}\Gamma _ {u}(\ell) = \sum _ {j=0}^{\infty}\sum _ {k=0}^{\infty}\Psi _ {j}\Sigma\Psi _ {k}^{\prime} = (\sum _ {j=0}^{\infty}\Psi _ {j})\Sigma(\sum _ {k=0}^{\infty}\Psi _ {k})^{\prime} = \Psi(1)\Sigma\Psi(1)^{\prime}$ (cf. `Result (14.21 moments of infinite-order moving average process)`). Second, for the vector $\mathop{\mathrm{ARMA}}\nolimits$ difference system $𝑨(\mathrm{L})\Delta Y _ {t} = 𝑩(\mathrm{L})e _ {t}$ where $𝑨(z) = \sum _ {j=0}^{p}𝑨 _ {j}z^{j}$ ($𝑨 _ {0} = 𝑰 _ {m}$) is invertible—meaning $\det(𝑨(z)) \ne 0$ for all complex $\vert z\vert \le 1$—and $\sum _ {j=0}^{\infty}\Vert 𝑩 _ {j}\Vert \lt \infty$, compactness of the closed unit disk $\lbrace\vert z\vert \le 1\rbrace$ implies $\det(𝑨(z)) \ne 0$ on $\lbrace\vert z\vert \le 1 + \delta\rbrace$ for some ${\delta \gt 0}$, so $𝑨(z)^{-1} = \mathop{\mathrm{adj}}\nolimits(𝑨(z))/\det(𝑨(z))$ is analytic on $\lbrace\vert z\vert \lt 1 + \delta\rbrace$ with exponentially decaying power-series coefficients (the companion-matrix bound $\Vert 𝑱𝑭^{j}𝑱^{\prime}\Vert \le C\rho^{j}$, ${\rho \lt 1}$, in the proof of `Theorem 15.7`). Hence $\Psi(z) := 𝑨(z)^{-1}𝑩(z)$ is absolutely summable with $\Psi(1) = 𝑨(1)^{-1}𝑩(1)$ (note $\det 𝑨(1) \ne 0$ by invertibility at $z = 1 \in \lbrace\vert z\vert \le 1\rbrace$!), giving $\Omega = 𝑨(1)^{-1}𝑩(1)\Sigma 𝑩(1)^{\prime}𝑨(1)^{-1\prime}$. In the scalar case ($m = 1$, $\Sigma = \sigma^{2} \gt 0$), $\omega^{2} = \sigma^{2}b(1)^{2}/a(1)^{2} \gt 0$ if and only if $b(1) \ne 0$ (assuming $\sigma^{2} \gt 0$, an implicit hypothesis omitted in the text: if $\sigma^{2} = 0$, $\omega^{2} = 0$ even when $b(1) \ne 0$).

**Note.** Section 16.5 Orders of Integration. Source passage: Ch_16/Ch_16.md, lines 235-237; manuscript p. 555.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/ARMALongRunCovariance.lean#L285-L312). Also: [`result_16_5_long_run_variance_arma_scalar`](../../../lean/Hansen_METRICS/Ch16/ARMALongRunCovariance.lean#L314-L360)

---

### Definition 16.3

**Depends on:** Definition 16.2

**Statement.**
**Definition 16.3** The vector process $Y _ {t}$ is **full rank** $I(0)$ if its long-run covariance matrix $\Omega$ is positive definite.

**Note (addendum).** Mathematical completion: Implicitly requires $Y _ {t} \in ℝ^{m}$ to be weakly stationary with finite, absolutely summable (or Cesàro-convergent) autocovariance matrices $\Gamma _ {Y}(\ell) = \mathop{\mathrm{cov}}\nolimits(Y _ {t}, Y _ {t-\ell})$ so that $\Omega = \sum _ {\ell=-\infty}^{\infty}\Gamma _ {Y}(\ell) \in ℝ^{m \times m}$ exists and is symmetric ($\Gamma _ {Y}(-\ell) = \Gamma _ {Y}(\ell)^{\prime} \implies \Omega^{\prime} = \Omega$). Then ${\Omega \gt 0}$ is equivalent to requiring that *every* nonzero linear combination $c^{\prime}Y _ {t}$ ($c \in ℝ^{m} \setminus \lbrace0\rbrace$) is scalar $I(0)$ under `Definition 16.2`, because the scalar long-run variance of $c^{\prime}Y _ {t}$ is $c^{\prime}\Omega c \gt 0$. By contrast, componentwise $I(0)$ only enforces $\Omega _ {jj} \gt 0$ for $j = 1, \dots, m$: for example, if $e _ {t} \stackrel{\text{i.i.d.}}{\sim} (0, 1)$ and $Y _ {t} = (e _ {t},\thinspace e _ {t} + \Delta e _ {t})^{\prime}$, both coordinates have $\Omega _ {11} = \Omega _ {22} = 1 \gt 0$ (each is $I(0){}$), yet $(-1, 1)Y _ {t} = \Delta e _ {t}$ is $I(-1)$ so $\Omega = 𝟏 _ {2}𝟏 _ {2}^{\prime}$ has rank ${1}$ and $Y _ {t}$ fails `Definition 16.3`.

**Note.** Strengthens componentwise $I(0)$ for a vector process $Y _ t$ by requiring its long-run covariance matrix $\Omega$ to be strictly positive definite, ruling out cointegrating or over-differenced linear combinations. Section 16.5 Orders of Integration. Source passage: Ch_16/Ch_16.md, lines 239-239; manuscript p. 555.

---

### Result (16.6 sample mean and linear trend regression under a unit root)

**Depends on:** Theorem 16.1, Theorem 16.4, Theorem 14.36

**Regime.** Unit root process $Y _ t$ satisfying $Z _ n(r) = n^{-1/2} Y _ {\lfloor nr \rfloor} \xrightarrow{d} B(r)$ (with $Y _ 0 = 0$), and OLS regression $Y _ t = \beta _ 0 + \beta _ 1 t + e _ t = X _ t'\beta + e _ t$ on $X _ t = (1, t)'$ with scaling $D _ n = \mathop{\mathrm{diag}}\nolimits(1, n)$.

**Delivers.** Non-degenerate Brownian functional limit distributions $n^{-1/2} \bar{Y} _ n \xrightarrow{d} \int _ 0^1 B(r) dr$, subsample mean limits on $[0, 1/2]$ and $[1/2, 1]$, and $D _ n n^{-1/2} \widehat{\beta} \xrightarrow{d} (\int _ 0^1 X(r)X(r)' dr)^{-1}(\int _ 0^1 X(r) B(r) dr)$.

**Statement.**
Let $\bar{Y} _ {n}=n^{-1} \sum _ {t=1}^{n} Y _ {t}$ be the sample mean. For simplicity assume $Y _ {0}=0$. Note that for $r \in\left[\frac{t}{n}, \frac{t+1}{n}\right)$,

$$
    \frac{1}{n^{1 / 2}} Y _ {t}=Z _ {n}(r)=n \int _ {t / n}^{(t+1) / n} Z _ {n}(r) d r .
$$

Taking the average for $t=0$ to $n-1$ we find

$$
    \frac{1}{n^{1 / 2}} \bar{Y} _ {n}=\frac{1}{n^{3 / 2}} \sum _ {t=0}^{n-1} Y _ {t}=\sum _ {t=0}^{n-1} \int _ {t / n}^{(t+1) / n} Z _ {n}(r) d r=\int _ {0}^{1} Z _ {n}(r) d r .
$$

This is the integral (or average) of $Z _ {n}(r)$ over $[0,1]$.

The continuous mapping theorem can be applied ${ }^{3}$. The above expression converges in distribution to the random variable $\int _ {0}^{1} B(r) d r$. This is the average of the Brownian motion over [0, 1].

Now consider sub-sample means. Let $\bar{Y} _ {1 n}=(n / 2)^{-1} \sum _ {t=0}^{n / 2-1} Y _ {t}$ and $\bar{Y} _ {2 n}=(n / 2)^{-1} \sum _ {t=n / 2}^{n-1} Y _ {t}$ be the sample means on the first-half and second-half of the sample, respectively. By a similar analysis as for the full-sample mean

$$
    \begin{aligned}
    & \frac{1}{n^{1 / 2}} \bar{Y} _ {1 n}=\frac{2}{n^{3 / 2}} \sum _ {t=0}^{n / 2-1} Y _ {t}=2 \int _ {0}^{1 / 2} Z _ {n}(r) d r \underset{d}{\longrightarrow} 2 \int _ {0}^{1 / 2} B(r) d r \cr
    & \frac{1}{n^{1 / 2}} \bar{Y} _ {2 n}=\frac{2}{n^{3 / 2}} \sum _ {t=n / 2}^{n-1} Y _ {t}=2 \int _ {1 / 2}^{1} Z _ {n}(r) d r \underset{d}{\longrightarrow} 2 \int _ {1 / 2}^{1} B(r) d r
    \end{aligned}
$$

which are the averages of $B(r)$ over the regions $[0,1 / 2]$ and [1/2,1]. These are distinct random variables. This gives rise to the prediction that if $Y _ {t}$ is a unit root process, sample averages will not be constant (even in large samples) and will vary across subsamples.

Furthermore, observe that the limit distributions were obtained after dividing by $n^{1 / 2}$. This means that without this standardization the sample mean would not be bounded in probability. This implies that the sample mean can be (randomly) large. This leads to the rather peculiar property that sample means will be large, random, and non-informative about population parameters. This means that interpreting simple statistics such as means is treacherous when the series may be a unit root process.

Now consider a linear regression of $Y _ {t}$ on a linear time trend. The model for estimation is

$$
    Y _ {t}=\beta _ {0}+\beta _ {1} t+e _ {t}=X _ {t}^{\prime} \beta+e _ {t}
$$

Together we obtain

$$
    \begin{aligned}
    D _ {n} n^{-1 / 2} \widehat{\beta} & =D _ {n} n^{-1 / 2}\left(\sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime}\right)^{-1}\left(\sum _ {t=1}^{n} X _ {t} Y _ {t}\right) \cr
    & =\left(D _ {n}^{-1} \frac{1}{n} \sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime} \mkern0mu D _ {n}^{-1}\right)^{-1}\left(D _ {n}^{-1} \frac{1}{n^{3/2}} \sum _ {t=1}^{n} X _ {t} Y _ {t}\right) \cr
    & \xrightarrow[d]{ }\left(\int _ {0}^{1} X(r) X(r)^{\prime} d r\right)^{-1}\left(\int _ {0}^{1} X(r) B(r) d r\right) .
    \end{aligned}
$$

This shows that the estimator $\widehat{\beta}$ has an asymptotic distribution which is a transformation of the Brownian motion $B(r)$. For compactness we often write the final expression as $\left(\int _ {0}^{1} X X^{\prime}\right)^{-1}\left(\int _ {0}^{1} X B\right)$.

**Proof.**
where $X _ {t}=(1, t)^{\prime}$. Again for simplicity assume that $Y _ {0}=0$. Take the least squares estimator $\widehat{\beta}$. Theorem 14.36 shows that

$$
    \begin{gathered}
    \frac{1}{n^{2}} \sum _ {t=1}^{n} t \rightarrow \int _ {0}^{1} r d r=\frac{1}{2} \cr
    \frac{1}{n^{3}} \sum _ {t=1}^{n} t^{2} \rightarrow \int _ {0}^{1} r^{2} d r=\frac{1}{3} .
    \end{gathered}
$$

Define

$$
    D _ {n}=\left[\begin{array}{cc}1 & 0 \cr 0 & n\end{array}\right] .
$$

We calculate that

$$
    D _ {n}^{-1} \frac{1}{n} \sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime} D _ {n}^{-1}=\left[\begin{array}{cc}
    \frac{1}{n} \sum _ {t=1}^{n} 1 & \frac{1}{n^{2}} \sum _ {t=1}^{n} t \cr
    \frac{1}{n^{2}} \sum _ {t=1}^{n} t & \frac{1}{n^{3}} \sum _ {t=1}^{n} t^{2}
    \end{array}\right] \rightarrow\left[\begin{array}{cc}
    1 & \int _ {0}^{1} r d r \cr
    \int _ {0}^{1} r d r & \int _ {0}^{1} r^{2} d r
    \end{array}\right]=\int _ {0}^{1} X(r) X(r)^{\prime} d r
$$

where $X(r)=(1, r)$.

An application of the continuous mapping theorem with Theorem 16.1 yields

$$
    D _ {n}^{-1} \frac{1}{n^{3 / 2}} \sum _ {t=1}^{n} X _ {t} Y _ {t}=\int _ {0}^{1} X(r) Z _ {n}(r) d r \underset{d}{\longrightarrow} \int _ {0}^{1} X(r) B(r) d r .
$$

**Note (printed slip).** In the trend-regression denominator derivation, the text prints 'where $X(r) = (1, r)$' without a transpose prime; read the column vector $X(r) = (1, r)'$, matching $X _ t = (1, t)'$ and $X(r)X(r)'$.

**Note (addendum).** Mathematical completion: Four points make these limits completely general and Lean-4-ready: (1) *Index alignment and arbitrary* $Y _ {0} = O _ {p}(1)$: Since $\bar{Y} _ {n} = n^{-1}\sum _ {t=1}^{n}Y _ {t}$ sums from $t = 1$ to $n$ whereas $\int _ {0}^{1}Z _ {n}(r)\thinspace dr = n^{-3/2}\sum _ {t=0}^{n-1}Y _ {t}$, their difference is $n^{-3/2}(Y _ {n} - Y _ {0}) = n^{-1}(Z _ {n}(1) - Z _ {n}(0)) = O _ {p}(n^{-1}) = o _ {p}(1)$ (and for $Y _ {0} \ne 0$, shifting $Z _ {n}$ by $n^{-1/2}Y _ {0} = o _ {p}(1)$ leaves all limits unchanged; similarly, when $n$ is odd in $\bar{Y} _ {1n}, \bar{Y} _ {2n}$, replacing $n/2$ by $\lfloor n/2 \rfloor$ alters the integrals by at most $O _ {p}(n^{-1}){}$). (2) *Continuity on* $\ell^{\infty}([0, 1]; ℝ^{m})$: For any bounded measurable deterministic weight $g : [0, 1] \to ℝ^{k}$, the linear map $\nu \mapsto \int _ {0}^{1}g(r)\nu(r)^{\prime}\thinspace dr$ is globally Lipschitz with respect to $\rho$ ($\Vert\int _ {0}^{1}g(\nu _ {1} - \nu _ {2})^{\prime}\thinspace dr\Vert \le (\int _ {0}^{1}\Vert g(r)\Vert\thinspace dr)\rho(\nu _ {1}, \nu _ {2}){}$), justifying the functional CMT (van der Vaart and Wellner (2023, Theorem 1.3.6)). Moreover, in the trend numerator, $D _ {n}^{-1}n^{-3/2}\sum _ {t=1}^{n}X _ {t}Y _ {t} = \int _ {0}^{1}X _ {n}(r)Z _ {n}(r)\thinspace dr + O _ {p}(n^{-1})$ where $X _ {n}(r) := (1, (\lfloor nr \rfloor)/n)^{\prime}$ satisfies $\sup _ {0 \le r \le 1}\Vert X _ {n}(r) - X(r)\Vert \le 1/n \to 0$. (3) *Explicit Gaussian laws*: Since Riemann sums of continuous Gaussian $B$ are jointly Gaussian, for scalar $B = \omega W$ we have $\int _ {0}^{1}B(r)\thinspace dr = \int _ {0}^{1}(1 - s)\thinspace dB(s) \sim \mathrm{N}(0, \omega^{2}/3)$, while $(2\int _ {0}^{1/2}W,\thinspace 2\int _ {1/2}^{1}W)^{\prime} \sim \mathrm{N}\bigl(0, \bigl[\substack{1/6\cr 1/4}\mkern4mu \substack{1/4\cr 2/3}\bigr]\bigr)$ has correlation $\sqrt{9/16} = 3/4 \lt 1$ (so $\bar{Y} _ {2n} - \bar{Y} _ {1n}$ satisfies $n^{-1/2}(\bar{Y} _ {2n} - \bar{Y} _ {1n}) \xrightarrow{d} \mathrm{N}(0, \frac{1}{3}\omega^{2}) \ne 0$ a.s.). (4) *General* $p$*-th degree polynomial trends*: For $X _ {t} = (1, t, \dots, t^{p})^{\prime}$ ($p \ge 0$), scaling by $\Upsilon _ {n} := n^{1/2}D _ {n} = \mathop{\mathrm{diag}}\nolimits(n^{1/2}, n^{3/2}, \dots, n^{p+1/2})$ yields $\Upsilon _ {n}^{-1}(\sum _ {t=1}^{n}X _ {t}X _ {t}^{\prime})\Upsilon _ {n}^{-1} \to 𝑴 _ {p} := \int _ {0}^{1}X(r)X(r)^{\prime}\thinspace dr = [\frac{1}{j + k + 1}] _ {0 \le j, k \le p}$ (`Theorem 14.36`); this $(p + 1) \times (p + 1)$ Hilbert matrix is strictly positive definite because $c^{\prime}𝑴 _ {p}c = \int _ {0}^{1}(\sum _ {j=0}^{p}c _ {j}r^{j})^{2}\thinspace dr \gt 0$ for every $c \in ℝ^{p+1} \setminus \lbrace0\rbrace$ (a nonzero polynomial has at most $p$ roots), giving $D _ {n}n^{-1/2}\widehat{\beta} = \Upsilon _ {n}n^{-1}\widehat{\beta} \xrightarrow{d} 𝑴 _ {p}^{-1}\int _ {0}^{1}X(r)B(r)\thinspace dr$ (for $p = 1$, $𝑴 _ {1} = \bigl[\substack{1\cr 1/2}\mkern4mu \substack{1/2\cr 1/3}\bigr]$ with $𝑴 _ {1}^{-1} = \bigl[\substack{4\cr -6}\mkern4mu \substack{-6\cr 12}\bigr]$).

**Note.** The sample-mean and subsample-mean limits are derived inline in the statement by Riemann integration of $Z _ n(r)$, while the trend-regression denominator and numerator limits are derived in the proof using Theorem 14.36 and the continuous mapping theorem. Section 16.6 Means, Local Means, and Trends. Source passage: Ch_16/Ch_16.md, lines 245-272, 280-284, 315-325; proof lines 286-313; manuscript p. 555-557.

**Note (references).** (1) van der Vaart, A. W. and Wellner, J. A. (2023). Weak Convergence and Empirical Processes: With Applications to Statistics, 2nd ed. Springer Series in Statistics. Springer, Cham. · [DOI 10.1007/978-3-031-29040-4](https://doi.org/10.1007/978-3-031-29040-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/UnitRootSampleMeanAndTrend.lean#L13-L36)

---

### Definition (16.7 demeaned and detrended Brownian motions and Brownian bridge)

**Depends on:** Definition 16.1

**Statement.**
Take demeaning. The demeaned version of $Y _ {t}$ is $Y _ {t}^{\ast}=Y _ {t}-\bar{Y} _ {n}$. An important observation is that $Y _ {t}^{\ast}$ is invariant to the initial condition $Y _ {0}$, so without loss of generality we simply assume $Y _ {0}=0$.

The normalized process is

$$
    Z _ {n}^{\ast}(r)=\frac{1}{\sqrt{n}} Y _ {\lfloor n r\rfloor}-\frac{1}{\sqrt{n}} \bar{Y} _ {n}=Z _ {n}(r)-Z _ {n}(1) \underset{d}{\rightarrow} B(r)-\int _ {0}^{1} B \stackrel{\text { def }}{=} B^{\ast}(r) .
$$

$B^{\ast}(r)$ is **demeaned Brownian motion**. It has the property that $\int _ {0}^{1} B^{\ast}(r) d r=0$.

Take linear detrending. Based on least squares estimation of a linear trend the detrended series is $Y _ {t}^{\ast \ast}=Y _ {t}-X _ {t}^{\prime} \widehat{\beta}$ where $X _ {t}=(1, t)^{\prime}$. Like the demeaned series the detrended series is invariant to $Y _ {0}$. The associated normalized process is

$$
    \begin{aligned}
    Z _ {n}^{\ast \ast}(r) & =\frac{1}{\sqrt{n}} Y _ {\lfloor n r\rfloor}-\frac{1}{\sqrt{n}} X _ {\lfloor n r\rfloor}^{\prime} \widehat{\beta} \cr
    & =Z _ {n}(r)-X(\lfloor n r\rfloor / n)^{\prime} D _ {n} \frac{1}{\sqrt{n}} \widehat{\beta} \cr
    & \xrightarrow[d]{ } B(r)-X(r)^{\prime}\left(\int _ {0}^{1} X X^{\prime}\right)^{-1}\left(\int _ {0}^{1} X B\right) \stackrel{\text { def }}{=} B^{\ast \ast}(r) .
    \end{aligned}
$$

$B^{\ast \ast}(r)$ is the continuous-time residual of the Brownian motion $B(r)$ projected orthogonal to $X(r)=$ $(1, r)^{\prime}$. We call $B^{\ast \ast}(r)$ **detrended Brownian motion**.

There is another method of detrending through first differencing. Suppose that $Y _ {t}=\beta _ {0}+\beta _ {1} t+Z _ {t}$. The first difference is $\Delta Y _ {t}=\beta _ {1}+\Delta Z _ {t}$. An estimator of $\beta _ {1}$ is the sample mean of $\Delta Y _ {t}$ :

$$
    \overline{\Delta Y} _ {n}=\frac{1}{n} \sum _ {t=1}^{n} \Delta Y _ {t}=\frac{Y _ {n}-Y _ {0}}{n} .
$$

The normalization $Z _ {0}=0$ implies $Y _ {0}=\beta _ {0}$ so an estimator of $\beta _ {0}$ is $Y _ {0}$. The detrended version of $Y _ {t}$ is $\widetilde{Y} _ {t}=Y _ {t}-Y _ {0}-(t / n)\left(Y _ {n}-Y _ {0}\right)$. The associated normalized process is

$$
    \widetilde{Z} _ {n}(r)=Z _ {n}(r)-\frac{\lfloor n r\rfloor}{n} Z _ {n}(1) \underset{d}{\longrightarrow} B(r)-r B(1) \stackrel{\text { def }}{=} V(r) .
$$

$V(r)$ is called a **Brownian Bridge** or a **tied-down Brownian motion**. It has the property that $V(0)=V(1)=$ 0 . It is also a detrended version of $B(r)$ but is distinct from the linearly detrended version $B^{\ast}(r)$.

**Note (printed slip).** In the demeaning display, the intermediate expression prints $Z _ n^\ast(r) = \frac{1}{\sqrt{n}} Y _ {\lfloor nr \rfloor} - \frac{1}{\sqrt{n}} \bar{Y} _ n = Z _ n(r) - Z _ n(1)$; since $n^{-1/2}\bar{Y} _ n = \int _ 0^1 Z _ n(s) ds$ rather than $Z _ n(1)$, read $Z _ n(r) - \int _ 0^1 Z _ n(s) ds$.

**Note (printed slip).** The sentence contrasting the Brownian bridge $V(r)$ with linearly detrended Brownian motion prints 'linearly detrended version $B^\ast(r)$'; read $B^{\ast\ast}(r)$, since $B^\ast(r)$ denotes demeaned Brownian motion.

**Note (addendum).** Mathematical completion: Viewing $L^{2}([0, 1]; ℝ^{m})$ componentwise as a Hilbert space with inner product $\langle f, g \rangle = \int _ {0}^{1}f(r)g(r)\thinspace dr$, $B^{\ast}(r) = B(r) - \int _ {0}^{1}B(s)\thinspace ds$ is the orthogonal projection residual onto $\lbrace1\rbrace^{\perp}$, while $B^{\ast\ast}(r) = B(r) - X(r)^{\prime}\bigl(\int _ {0}^{1}XX^{\prime}\bigr)^{-1}\int _ {0}^{1}XB = B(r) - (4 - 6r)\int _ {0}^{1}B(s)\thinspace ds - (-6 + 12r)\int _ {0}^{1}sB(s)\thinspace ds$ is the orthogonal projection residual onto $\mathop{\mathrm{span}}\nolimits\lbrace1, r\rbrace^{\perp}$ ($\int _ {0}^{1}B^{\ast\ast}(r)\thinspace dr = \int _ {0}^{1}rB^{\ast\ast}(r)\thinspace dr = 0$). Writing $B(r) = \int _ {0}^{1}\mathbb{1}\lbrace u \le r\rbrace\thinspace dB(u)$ yields the Wiener-integral representation $B^{\ast\ast}(r) = \int _ {0}^{1}G^{\ast\ast}(r, u)\thinspace dB(u)$ with $G^{\ast\ast}(r, u) = \mathbb{1}\lbrace u \le r\rbrace - (1 - u)(1 - 3u + 6ru)$, so all three processes are mean-zero continuous Gaussian processes with marginal variances $\mathop{\mathrm{var}}\nolimits(B^{\ast}(r)) = \bigl(\frac{1}{3} - r(1 - r)\bigr)\Omega$, $\mathop{\mathrm{var}}\nolimits(V(r)) = r(1 - r)\Omega$, and $\mathop{\mathrm{var}}\nolimits(B^{\ast\ast}(r)) = \bigl(\frac{2}{15} - \frac{6}{5}r(1 - r) + 4r^{2}(1 - r)^{2}\bigr)\Omega$ (confirming free endpoints $\mathop{\mathrm{var}}\nolimits(B^{\ast\ast}(0)) = \mathop{\mathrm{var}}\nolimits(B^{\ast\ast}(1)) = \frac{2}{15}\Omega$ vs pinned endpoints $\mathop{\mathrm{var}}\nolimits(V(0)) = \mathop{\mathrm{var}}\nolimits(V(1)) = 0$, and integrated expected squared norms $\frac{1}{6}\mathop{\mathrm{tr}}\nolimits(\Omega)$ for $B^{\ast}$ and $V$ vs $\frac{1}{15}\mathop{\mathrm{tr}}\nolimits(\Omega)$ for $B^{\ast\ast}$). Furthermore, if the true data-generating process contains a deterministic intercept and linear trend $Y _ {t} = \gamma _ {0} + \gamma _ {1}t + Y _ {t}^{0}$ with $Y _ {t}^{0} \sim I(1)$, $Y _ {t}^{\ast}$ is invariant to $\gamma _ {0}$ (eliminating any initial condition $Y _ {0}$), whereas both $Y _ {t}^{\ast\ast}$ and $\widetilde{Y} _ {t}$ are algebraically invariant to $(\gamma _ {0}, \gamma _ {1})$ because $(1, t)^{\prime}$ lies in the column space of the OLS trend regressors and $\widetilde{Y} _ {t} = Y _ {t}^{0} - Y _ {0}^{0} - (t/n)(Y _ {n}^{0} - Y _ {0}^{0})$ cancels $\gamma _ {0} + \gamma _ {1}t$ identically.

**Note.** Defines the demeaned series $Y _ t^\ast = Y _ t - \bar{Y} _ n$ and demeaned Brownian motion $B^\ast(r) = B(r) - \int _ 0^1 B$, the OLS linearly detrended series $Y _ t^{\ast\ast} = Y _ t - X _ t'\widehat{\beta}$ and detrended Brownian motion $B^{\ast\ast}(r) = B(r) - X(r)'(\int _ 0^1 XX')^{-1}(\int _ 0^1 XB)$, and the first-difference detrended series $\widetilde{Y} _ t = Y _ t - Y _ 0 - (t/n)(Y _ n - Y _ 0)$ and Brownian bridge (tied-down Brownian motion) $V(r) = B(r) - r B(1)$, together with their normalized sample processes $Z _ n^\ast(r)$, $Z _ n^{\ast\ast}(r)$, and $\widetilde{Z} _ n(r)$. Section 16.7 Demeaning and Detrending. Source passage: Ch_16/Ch_16.md, lines 333-367; manuscript p. 557-558.

---

### Theorem 16.5

**Depends on:** Theorem 16.3, Theorem 16.4, Result (16.6 sample mean and linear trend regression under a unit root), Definition (16.7 demeaned and detrended Brownian motions and Brownian bridge)

**Regime.** Unit root process $Y _ t$ satisfying the conditions of either Theorem 16.3 or Theorem 16.4 as $n \to \infty$.

**Delivers.** Functional weak convergence of the demeaned process $Z _ n^\ast(r) \xrightarrow{d} B^\ast(r)$, OLS linearly detrended process $Z _ n^{\ast\ast}(r) \xrightarrow{d} B^{\ast\ast}(r)$, and first-difference detrended process $\widetilde{Z} _ n(r) \xrightarrow{d} V(r)$.

**Statement.**
**Theorem 16.5** Under the conditions of either Theorem 16.3 or Theorem 16.4, then as $n \rightarrow \infty$

1. $Z _ {n}^{\ast}(r) \xrightarrow[d]{ } B^{\ast}(r)$
2. $Z _ {n}^{\ast \ast}(r) \xrightarrow[d]{ } B^{\ast \ast}(r)$
3. $\widetilde{Z} _ {n}(r) \xrightarrow[d]{ } V(r)$.

**Proof.** Not proved separately in source; the three weak limits are established inline in Definition (16.7 demeaned and detrended Brownian motions and Brownian bridge) via the continuous mapping theorem from Theorem 16.3, Theorem 16.4, and Result (16.6 sample mean and linear trend regression under a unit root).

**Note (addendum).** Mathematical completion (omitted proof via uniform-metric CMT): Under `Theorem 16.3` or `Theorem 16.4`, replacing $Y _ {t}$ by $Y _ {t} - Y _ {0}$ leaves $Y _ {t}^{\ast}$, $Y _ {t}^{\ast\ast}$, and $\widetilde{Y} _ {t}$ algebraically unchanged, so we may assume $Y _ {0} = 0$, giving $Z _ {n} \xrightarrow{d} B$ in $(\ell^{\infty}([0, 1]; ℝ^{m}), \rho)$ with $𝑴 _ {1} = \int _ {0}^{1}X(s)X(s)^{\prime}\thinspace ds = \bigl[\substack{1\cr 1/2}\mkern4mu \substack{1/2\cr 1/3}\bigr] \gt 0$ ($X(s) = (1, s)^{\prime}$). Define the three linear operators $T _ {1}, T _ {2}, T _ {3} : \ell^{\infty}([0, 1]; ℝ^{m}) \to \ell^{\infty}([0, 1]; ℝ^{m})$ by $(T _ {1}\nu)(r) := \nu(r) - \int _ {0}^{1}\nu(s)\thinspace ds$, $(T _ {2}\nu)(r) := \nu(r) - (\int _ {0}^{1}\nu(s)X(s)^{\prime}\thinspace ds)𝑴 _ {1}^{-1}X(r)$, and $(T _ {3}\nu)(r) := \nu(r) - r\nu(1)$. Each $T _ {j}$ is bounded and linear—hence globally Lipschitz and continuous—under the uniform metric $\rho$: $\rho(T _ {1}\nu _ {1}, T _ {1}\nu _ {2}) \le 2\rho(\nu _ {1}, \nu _ {2})$, $\rho(T _ {3}\nu _ {1}, T _ {3}\nu _ {2}) \le 2\rho(\nu _ {1}, \nu _ {2})$, and $\rho(T _ {2}\nu _ {1}, T _ {2}\nu _ {2}) \le (1 + \sup _ {0 \le r \le 1}\Vert X(r)\Vert\thinspace\Vert 𝑴 _ {1}^{-1}\Vert\int _ {0}^{1}\Vert X(s)\Vert\thinspace ds)\rho(\nu _ {1}, \nu _ {2})$. By the functional Continuous Mapping Theorem (van der Vaart and Wellner (2023, Theorem 1.3.6)), $T _ {1}Z _ {n} \xrightarrow{d} T _ {1}B = B^{\ast}$, $T _ {2}Z _ {n} \xrightarrow{d} T _ {2}B = B^{\ast\ast}$, and $T _ {3}Z _ {n} \xrightarrow{d} T _ {3}B = V$. Finally, the finite-sample discretization remainders vanish uniformly on $[0, 1]$: (1) $\rho(Z _ {n}^{\ast}, T _ {1}Z _ {n}) = \vert n^{-3/2}(Y _ {n} - Y _ {0})\vert = n^{-1}\Vert Z _ {n}(1)\Vert = O _ {p}(n^{-1}) \xrightarrow{p} 0$; (2) since $𝑴 _ {1n} := D _ {n}^{-1}n^{-1}\sum _ {t=1}^{n}X _ {t}X _ {t}^{\prime}D _ {n}^{-1} = 𝑴 _ {1} + O(n^{-1})$ is invertible for all $n \ge 2$ and $\sup _ {0 \le r \le 1}\Vert X(\lfloor nr \rfloor / n) - X(r)\Vert \le n^{-1}$, $\rho(Z _ {n}^{\ast\ast}, T _ {2}Z _ {n}) = O _ {p}(n^{-1}) \xrightarrow{p} 0$; and (3) $\rho(\widetilde{Z} _ {n}, T _ {3}Z _ {n}) = \sup _ {0 \le r \le 1}\vert r - \lfloor nr \rfloor / n\vert\thinspace\Vert Z _ {n}(1)\Vert \le n^{-1}\Vert Z _ {n}(1)\Vert = O _ {p}(n^{-1}) \xrightarrow{p} 0$. Functional Slutsky yields Parts 1–3.

**Note.** Section 16.7 Demeaning and Detrending. Source passage: Ch_16/Ch_16.md, lines 371-375; manuscript p. 558.

**Note (references).** (1) van der Vaart, A. W. and Wellner, J. A. (2023). Weak Convergence and Empirical Processes: With Applications to Statistics, 2nd ed. Springer Series in Statistics. Springer, Cham. · [DOI 10.1007/978-3-031-29040-4](https://doi.org/10.1007/978-3-031-29040-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/UnitRootLinearTrend.lean#L557-L594). Also: [`theorem_16_5_of_theorem_16_3`](../../../lean/Hansen_METRICS/Ch16/UnitRootSampleMeanAndTrend.lean#L38-L65)

---

### Definition 16.4

**Depends on:** none

**Statement.**
**Definition 16.4** The **stochastic integral** of vector-valued $X(r)$ with respect to vector-valued $Z(r)$ over $[0,1]$ is

$$
    \int _ {0}^{1} X d Z^{\prime}=\int _ {0}^{1} X(r) d Z(r)^{\prime}=\mathop{\mathrm{plim}}\nolimits _ {N \rightarrow \infty} \sum _ {i=0}^{N-1} X\left(\frac{i}{N}\right)\left(Z\left(\frac{i+1}{N}\right)-Z\left(\frac{i}{N}\right)\right)^{\prime} .
$$

**Note (addendum).** Mathematical completion: For $X(r) \in ℝ^{k}$ and $Z(r) \in ℝ^{m}$, $\int _ {0}^{1}X(r)\thinspace dZ(r)^{\prime}$ is a $k \times m$ random matrix; however, the forward-increment dyadic/uniform-grid probability limit does *not* exist for arbitrary processes $(X, Z)$ unless $Z$ is a semimartingale and $X$ is adapted (or lies in a finite-dimensional span of deterministic/smooth plus adapted processes). Specifically, on a filtered probability space $(\Omega, ℱ, (ℱ _ {r}) _ {0 \le r \le 1}, ℙ)$ where $Z(r) = B(r)$ is an $(ℱ _ {r})$-Brownian motion with covariance $\Sigma$ ($B(r) - B(s) \perp ℱ _ {s}$ for $r \gt s$) and $X$ is an $(ℱ _ {r})$-adapted càdlàg (or left-continuous) process satisfying $\int _ {0}^{1}𝔼\Vert X(r)\Vert^{2}\thinspace dr \lt \infty$, the Riemann-Itô sums $I _ {N} := \sum _ {i=0}^{N-1}X(i/N)(B((i+1)/N) - B(i/N))^{\prime}$ satisfy the Itô $L^{2}$-isometry $𝔼\Vert I _ {N} - I _ {M}\Vert _ {F}^{2} = \mathop{\mathrm{tr}}\nolimits(\Sigma)\int _ {0}^{1}𝔼\Vert X(\lfloor Nr \rfloor / N) - X(\lfloor Mr \rfloor / M)\Vert^{2}\thinspace dr \to 0$ as $N, M \to \infty$ (by dominated convergence from left-limits/a.e. continuity of càdlàg paths; see Chung and Williams (1990, Chapter 2), and cf. Davidson (1994, Lemma 30.9) for the density of simple integrands), so $I _ {N}$ converges in $L^{2}$—hence in probability—to a unique limit $\int _ {0}^{1}X\thinspace dB^{\prime}$ independent of the mesh sequence, with $𝔼[\int _ {0}^{1}X\thinspace dB^{\prime}] = 0$ and $𝔼[\mathop{\mathrm{vec}}\nolimits(\int _ {0}^{1}X\thinspace dB^{\prime})\mathop{\mathrm{vec}}\nolimits(\int _ {0}^{1}X\thinspace dB^{\prime})^{\prime}] = \Sigma \otimes \int _ {0}^{1}𝔼[X(r)X(r)^{\prime}]\thinspace dr$ (extending by localization to $\int _ {0}^{1}\Vert X(r)\Vert^{2}\thinspace dr \lt \infty$ a.s.). Evaluating $X$ at the left endpoint $i/N$ is critical: evaluating at the midpoint $(i + 1/2)/N$ (Stratonovich integral) or right endpoint $(i + 1)/N$ shifts the limit of $\int _ {0}^{1}W\thinspace dW$ by $+\frac{1}{2}$ or $+1$ because Brownian motion has nonzero quadratic variation $[W] _ {1} = 1$ on $[0, 1]$.

**Note.** Defines the Itô-type forward-increment stochastic integral $\int _ 0^1 X dZ' = \mathop{\mathrm{plim}}\nolimits _ {N \to \infty} \sum _ {i=0}^{N-1} X(i/N)(Z((i+1)/N) - Z(i/N))'$ of vector-valued $X(r)$ with respect to vector-valued $Z(r)$ over $[0, 1]$. Section 16.8 Stochastic Integrals. Source passage: Ch_16/Ch_16.md, lines 395-399; manuscript p. 559.

**Note (references).** (1) Chung, Kai Lai and Ruth J. Williams (1990): *Introduction to Stochastic Integration*, Second Edition, Birkhäuser. · [DOI 10.1007/978-1-4612-4480-6](https://doi.org/10.1007/978-1-4612-4480-6) · [ISBN 0-8176-3386-3](https://openlibrary.org/books/OL1849606M) (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

---

### Theorem 16.6

**Depends on:** Definition 16.1, Definition 16.4, Definition (16.2 partial sum process)

**Regime.** Martingale difference sequence $(e _ t, ℱ _ t)$ with $𝔼[e _ t e _ t'] = \Sigma \lt \infty$, adapted regressor $X _ t \in ℱ _ t$, and joint weak convergence $(X _ n(r), S _ n(r)) \xrightarrow{d} (X(r), B(r))$.

**Delivers.** Weak convergence of the sample moment $\int _ 0^1 X _ n dS _ n' = n^{-1/2} D _ n^{-1} \sum _ {t=1}^{n-1} X _ t e _ {t+1}' \xrightarrow{d} \int _ 0^1 X dB'$ to a stochastic integral with respect to Brownian motion $B(r)$.

**Statement.**
**Theorem 16.6** If ( $e _ {t}, ℱ _ {t}$ ) is a martingale difference sequence, $𝔼\left[e _ {t} e _ {t}^{\prime}\right]=\Sigma\lt\infty$, $X _ {t} \in ℱ _ {t}$, and $\left(X _ {n}(r), S _ {n}(r)\right) \xrightarrow[d]{ }(X(r), B(r))$ then

$$
    \int _ {0}^{1} X _ {n} d S _ {n}^{\prime}=\frac{1}{\sqrt{n}} D _ {n}^{-1} \sum _ {t=1}^{n-1} X _ {t} e _ {t+1} \underset{d}{\longrightarrow} \int _ {0}^{1} X d B^{\prime}
$$

where $B(r)$ is a Brownian motion with covariance matrix $\Sigma$.

**Proof.** Not proved in source. The book says: "A general statement of the conditions has been provided by Kurtz and Protter (1991, Theorem 2.2). The following is a simplification of their result."

**Note (printed slip).** The display inside the theorem prints $\sum _ {t=1}^{n-1} X _ t e _ {t+1}$ without a transpose prime on $e _ {t+1}$ (and starts at $t=1$, whereas the step-function identity before the theorem sums from $t=0$); for vector-valued $e _ {t+1}$ read $X _ t e _ {t+1}'$ to match $\int _ 0^1 X _ n dS _ n'$ and $\int _ 0^1 X dB'$.

**Note (addendum).** Mathematical completion (omitted proof of weak convergence to stochastic integrals): First note *why* the Continuous Mapping Theorem on $(D[0, 1], \rho)$ cannot prove `Theorem 16.6`: Brownian paths have infinite total variation a.s., so $(X, S) \mapsto \int _ {0}^{1}X(r-)\thinspace dS(r)^{\prime}$ is not even defined on all of $D[0, 1]^{2}$ and is discontinuous under $\rho$ on piecewise-smooth paths (for example, $X^{(k)}(r) = k^{-1/2}\cos(2\pi kr)$ and $S^{(k)}(r) = k^{-1/2}\sin(2\pi kr)$ satisfy $\rho(X^{(k)}, 0) = \rho(S^{(k)}, 0) = k^{-1/2} \to 0$, yet $\int _ {0}^{1}X^{(k)}(r)\thinspace dS^{(k)}(r) = 2\pi \int _ {0}^{1}\cos^{2}(2\pi kr)\thinspace dr = \pi \ne 0$). Assume $(e _ {t}, ℱ _ {t})$ is a strictly stationary, ergodic MDS (or an MDS satisfying $\sup _ {t}𝔼[\Vert e _ {t}\Vert^{2} \mid ℱ _ {t-1}] \le C \lt \infty$ a.s., or Uniformly Integrable conditional variances as in Kurtz and Protter (1991, Theorem 2.2), where $S _ {n}$ satisfies P-UT: $\sup _ {n}𝔼[\Vert\int _ {0}^{1}H _ {n}\thinspace dS _ {n}\Vert^{2}] \lt \infty$ over predictable step integrands $\Vert H _ {n}\Vert \le 1$; see also Chan and Wei (1988, Theorem 2.4) and Davidson (1994, Theorem 30.13)), and let $X _ {n}(r) := D _ {n}^{-1}X _ {\lfloor nr \rfloor}$ (starting the sum at $t = 1$ vs $t = 0$ differs by $n^{-1/2}D _ {n}^{-1}X _ {0}e _ {1}^{\prime} = o _ {p}(1)$ when $D _ {n}^{-1}X _ {0} = o _ {p}(n^{1/2}){}$) converge jointly with $S _ {n}$ in $(D([0, 1]; ℝ^{k+m}), J _ {1})$ (which follows from uniform convergence whenever $(X, B)$ is a.s. continuous, as in all applications in Chapter 16). To prove $\int _ {0}^{1}X _ {n}\thinspace dS _ {n}^{\prime} \xrightarrow{d} \int _ {0}^{1}X\thinspace dB^{\prime}$ when $(X, B)$ is a.s. continuous and $𝔼[\Vert e _ {t+1}\Vert^{2} \mid ℱ _ {t}] \le C$ (the general MDS case reduces to bounded conditional variance by stopping at $\tau _ {n,M} := \inf\lbrace t : \sup _ {s \le t}\Vert X _ {n}(s/n)\Vert \gt M \text{ or } n^{-1}\sum _ {j=1}^{t}𝔼[\Vert e _ {j}\Vert^{2} \mid ℱ _ {j-1}] \gt M\rbrace$, which satisfies $\lim _ {M \to \infty}\limsup _ {n \to \infty}ℙ(\tau _ {n,M} \lt n) = 0$): for each integer $K \ge 1$, define the coarse-grid step approximation $X _ {n}^{(K)}(r) := X _ {n}(\lfloor Kr \rfloor / K)$ and $X^{(K)}(r) := X(\lfloor Kr \rfloor / K)$. For fixed $K$, $\int _ {0}^{1}X _ {n}^{(K)}\thinspace dS _ {n}^{\prime} = \sum _ {j=0}^{K-1}X _ {n}(j/K)(S _ {n}((j+1)/K) - S _ {n}(j/K))^{\prime}$ is a continuous finite-dimensional function of $(X _ {n}, S _ {n})$ at every continuous $(X, B)$, so joint weak convergence gives $\int _ {0}^{1}X _ {n}^{(K)}\thinspace dS _ {n}^{\prime} \xrightarrow{d} \sum _ {j=0}^{K-1}X(j/K)(B((j+1)/K) - B(j/K))^{\prime} =: I^{(K)}$, and as $K \to \infty$, $I^{(K)} \xrightarrow{p} \int _ {0}^{1}X\thinspace dB^{\prime}$ by `Definition 16.4` (noting that for every $0 \le s \lt r \le 1$ and bounded continuous $g$, $𝔼[g(X(u), B(u) : u \le s)(B(r) - B(s))] = \lim _ {n \to \infty}𝔼[g(X _ {n}(u), S _ {n}(u) : u \le s)(S _ {n}(r) - S _ {n}(s))] = 0$ by MDS orthogonality and uniform integrability of $S _ {n}(r)$, proving $B$ is a Brownian motion with respect to the natural filtration of $(X, B)$!). Meanwhile, on the stopped event $\lbrace\tau _ {n,M} = n\rbrace$, Doob's martingale orthogonality yields $𝔼\Vert\int _ {0}^{1}(X _ {n}^{\tau} - X _ {n}^{\tau,(K)})\thinspace dS _ {n}^{\prime}\Vert _ {F}^{2}$ ${} = \frac{1}{n}\sum _ {t=1}^{n-1}𝔼[\Vert X _ {n}^{\tau}(t/n) - X _ {n}^{\tau}(\lfloor Kt/n \rfloor / K)\Vert^{2}\mathop{\mathrm{tr}}\nolimits(𝔼[e _ {t+1}e _ {t+1}^{\prime} \mid ℱ _ {t}])]$ ${} \le 4M^{2}ℙ(\sup _ {\vert u-v\vert \le 1/K}\Vert X _ {n}(u) - X _ {n}(v)\Vert \gt \varepsilon)\cdot C + \varepsilon^{2}C$ ${} \to 0$ as $n \to \infty$ then $K \to \infty$ then ${\varepsilon \downarrow 0}$ by asymptotic equicontinuity of $X _ {n}$. Applying Billingsley's converging-together lemma (Billingsley (1999, Theorem 3.2)) completes the proof.

**Note.** Section 16.8 Stochastic Integrals. Source passage: Ch_16/Ch_16.md, lines 409-415; manuscript p. 560.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Chan, Ngai H. and Ching Z. Wei (1988): “Limiting distributions of least squares estimates of unstable autoregressive processes,” *The Annals of Statistics*, 16, 367-401. · [DOI 10.1214/aos/1176350711](https://doi.org/10.1214/aos/1176350711) (3) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (4) Kurtz, Thomas G. & Phillip Protter (1991): “Weak limit theorems for stochastic integrals and stochastic differential equations,” *The Annals of Probability*, 19, 1035-1070. · [DOI 10.1214/aop/1176990334](https://doi.org/10.1214/aop/1176990334)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/StochasticForwardLimit.lean#L14-L75). Also: [`theorem_16_6_unconditional`](../../../lean/Hansen_METRICS/Ch16/StochasticForwardLimit.lean#L78-L132)

---

[Previous part](part_01.md) · [Next part](part_03.md)
