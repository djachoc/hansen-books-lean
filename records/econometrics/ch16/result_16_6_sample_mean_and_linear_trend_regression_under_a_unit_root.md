[Econometrics: records](../README.md) / [`ch16`](README.md)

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
