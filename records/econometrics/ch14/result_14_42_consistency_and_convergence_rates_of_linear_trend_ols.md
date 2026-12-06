[Econometrics: records](../README.md) / [`ch14`](README.md)

### Result (14.42 consistency and convergence rates of linear trend OLS)

**Depends on:** Definition (14.42 linear and quadratic time trend models and detrending), Result (14.13 convergence of normalized sample mean variance), Theorem 14.15, Theorem 14.36

**Regime.** linear trend model Y_t = beta_0 + beta_1 t + u_t (14.57) with stationary error u_t satisfying the mixing and moment conditions of Theorem 14.15

**Delivers.** joint stochastic boundedness (n^{1/2}(beta_hat_0 - beta_0), n^{3/2}(beta_hat_1 - beta_1))' = O_p(1), establishing n^{1/2}-consistency of beta_hat_0 and n^{3/2}-consistency of beta_hat_1

**Statement.**

$$
    \binom{n^{1 / 2}\left(\widehat{\beta} _ {0}-\beta _ {0}\right)}{n^{3 / 2}\left(\widehat{\beta} _ {1}-\beta _ {1}\right)}=O _ {p}(1) .
$$

This shows that both coefficients are consistent, $\widehat{\beta} _ {0}$ converges at the standard $n^{1 / 2}$ rate, and $\widehat{\beta} _ {1}$ converges at the faster $n^{3 / 2}$ rate.

The consistency of the coefficient estimators (and their rates of convergence) can be used to show that linear detrending (regression of $Y _ {t}$ on an intercept and time trend to obtain a residual $\widehat{u} _ {t}$ ) is consistent for the error $u _ {t}$ in (14.57).

**Referenced equations:**

$$
    Y _ {t}=\beta _ {0}+\beta _ {1} t+u _ {t} \qquad (14.57)
$$

**Proof.**
Let us demonstrate that the least squares estimator of the coefficients in (14.57) is consistent. We can write the estimator as

$$
    \binom{\widehat{\beta} _ {0}-\beta _ {0}}{\widehat{\beta} _ {1}-\beta _ {1}}=\left(\begin{array}{cc}
    n & \sum _ {t=1}^{n} t \cr
    \sum _ {t=1}^{n} t & \sum _ {t=1}^{n} t^{2}
    \end{array}\right)^{-1}\binom{\sum _ {t=1}^{n} u _ {t}}{\sum _ {t=1}^{n} t u _ {t}} .
$$

Theorem 14.36 implies that

$$
    \frac{1}{n^{2}} \sum _ {t=1}^{n} t \rightarrow \frac{1}{2}
$$

and

$$
    \frac{1}{n^{3}} \sum _ {t=1}^{n} t^{2} \rightarrow \frac{1}{3} .
$$

What is interesting about these results is that the sums require normalizations other than $n^{-1}$ !

To handle this in multiple regression it is convenient to define a scaling matrix which normalizes each element in the regression by its convergence rate. Define the matrix

$$
    D _ {n}=\left[\begin{array}{ll}1 & 0 \cr 0 & n\end{array}\right] .
$$

The first diagonal element is the intercept and second for the time trend. Then

$$
    \begin{aligned}
    D _ {n}\binom{\widehat{\beta} _ {0}-\beta _ {0}}{\widehat{\beta} _ {1}-\beta _ {1}} & =D _ {n}\left(\begin{array}{cc}
    n & \sum _ {t=1}^{n} t \cr
    \sum _ {t=1}^{n} t & \sum _ {t=1}^{n} t^{2}
    \end{array}\right)^{-1} D _ {n} D _ {n}^{-1}\binom{\sum _ {t=1}^{n} u _ {t}}{\sum _ {t=1}^{n} t u _ {t}} \cr
    & =\left(D _ {n}^{-1}\left(\begin{array}{cc}
    n & \sum _ {t=1}^{n} t \cr
    \sum _ {t=1}^{n} t & \sum _ {t=1}^{n} t^{2}
    \end{array}\right) D _ {n}^{-1}\right)^{-1}\binom{\sum _ {t=1}^{n} u _ {t}}{\frac{1}{n} \sum _ {t=1}^{n} t u _ {t}} \cr
    & =\left(\begin{array}{cc}
    n & \frac{1}{n} \sum _ {t=1}^{n} t \cr
    \frac{1}{n} \sum _ {t=1}^{n} t & \frac{1}{n^{2}} \sum _ {t=1}^{n} t^{2}
    \end{array}\right)^{-1}\binom{\sum _ {i=1}^{n} u _ {t}}{\frac{1}{n} \sum _ {i=1}^{n} t u _ {t}} .
    \end{aligned}
$$

Multiplying by $n^{1 / 2}$ we obtain

$$
    \binom{n^{1 / 2}\left(\widehat{\beta} _ {0}-\beta _ {0}\right)}{n^{3 / 2}\left(\widehat{\beta} _ {1}-\beta _ {1}\right)}=\left(\begin{array}{cc}
    1 & \frac{1}{n^{2}} \sum _ {t=1}^{n} t \cr
    \frac{1}{n^{2}} \sum _ {t=1}^{n} t & \frac{1}{n^{3}} \sum _ {t=1}^{n} t^{2}
    \end{array}\right)^{-1}\binom{\frac{1}{n^{1 / 2}} \sum _ {t=1}^{n} u _ {t}}{\frac{1}{n^{3 / 2}} \sum _ {t=1}^{n} t u _ {t}} .
$$

The denominator matrix satisfies

$$
    \left(\begin{array}{cc}
    1 & \frac{1}{n^{2}} \sum _ {t=1}^{n} t \cr
    \frac{1}{n^{2}} \sum _ {t=1}^{n} t & \frac{1}{n^{3}} \sum _ {t=1}^{n} t^{2}
    \end{array}\right) \rightarrow\left(\begin{array}{cc}
    1 & \frac{1}{2} \cr
    \frac{1}{2} & \frac{1}{3}
    \end{array}\right)
$$

which is invertible. Setting $X _ {n t}=(t / n, 1)$, the numerator vector can be written as $n^{-1 / 2} \sum _ {t=1}^{n} X _ {n t} u _ {t}$. It has variance

$$
    \begin{aligned}
    \left\Vert\mathop{\mathrm{var}}\nolimits\left[\frac{1}{n^{1 / 2}} \sum _ {t=1}^{n} X _ {n t} u _ {t}\right]\right\Vert & =\left\Vert\frac{1}{n} \sum _ {t=1}^{n} \mkern0mu \sum _ {j=1}^{n} X _ {n t} X _ {n j}^{\prime} 𝔼\left[u _ {t} u _ {j}\right]\right\Vert \cr
    & \leq \sqrt{2} \sum _ {\ell=-\infty}^{\infty}\left\Vert 𝔼\left[u _ {t} u _ {j}\right]\right\Vert\lt\infty
    \end{aligned}
$$

by Theorem 14.15 if $u _ {t}$ satisfies the mixing and moment conditions for the central limit theorem. This means that the numerator vector is $O _ {p}(1)$. (It is also asymptotically normal but we defer this demonstration for now.) We conclude that

**Note (printed slip).** In the third line of the display for $D _ {n}(\widehat{\beta}-\beta)$, the numerator vector prints summation index $i=1$ while the summands are $u _ {t}$ and $t u _ {t}$; read $\sum _ {t=1}^{n} u _ {t}$ and $\frac{1}{n}\sum _ {t=1}^{n} t u _ {t}$.

**Note (printed slip).** In the variance bound for $n^{-1/2}\sum _ {t=1}^{n} X _ {nt} u _ {t}$, the second line prints $\sqrt{2}\sum _ {\ell=-\infty}^{\infty}\Vert 𝔼[u _ {t} u _ {j}]\Vert$ with unbound index $j$ and factor $\sqrt{2}$; since $X _ {n t}=(t/n,1)$ has $\Vert X _ {nt} X _ {nj}^{\prime}\Vert \leq 2$, read $2\sum _ {\ell=-\infty}^{\infty} \vert 𝔼[u _ {t} u _ {t-\ell}]\vert$.

**Note (addendum).** Mathematical completion: Make all hypotheses, minor printed slips, and asymptotic steps completely explicit for Lean 4 formalization (cf. Hamilton (1994, Section 16.1)): (1) *Exact hypotheses on* $u _ t$: In (14.57) $Y _ t = \beta _ 0 + \beta _ 1 t + u _ t$, assume $𝔼[u _ t] = 0$ (needed so $𝔼[\sum _ {t=1}^n X _ {nt}u _ t] = 0$ and the variance bound controls the uncentered $L^2$ norm, identifying $\beta _ 0$!) and covariance stationarity of $(u _ t) _ {t \in ℤ}$ with absolutely summable autocovariances $\sum _ {\ell=-\infty}^\infty \vert\gamma _ u(\ell)\vert \lt \infty$ (which is already implied by the mixing and moment conditions of `Theorem 14.15`: strict stationarity, $𝔼\vert u _ t\vert^r \lt \infty$ for some $r \gt 2$, and $\sum _ {\ell=1}^\infty \alpha _ u(\ell)^{1 - 2/r} \lt \infty$, by Davydov's inequality `Theorem 14.13`(2)—note that absolute summability $\sum _ {\ell \in ℤ} \vert\gamma _ u(\ell)\vert \lt \infty$ alone already suffices for the $O _ p(1)$ variance bound!). (2) *Bookkeeping repairs in lines 1918–1948*: (i) In (14.57)'s display on p. 493 (line 1918), the dummy summation index $i = 1$ in $\sum _ {i=1}^n u _ t$ and $\sum _ {i=1}^n t u _ t$ should read $t = 1$; (ii) in line 1943, to match the column order of $(n^{-1/2}\sum _ {t=1}^n u _ t,\thinspace n^{-3/2}\sum _ {t=1}^n t u _ t)'$, set $X _ {nt} := (1, t/n)' \in ℝ^2$ (the text writes $(t/n, 1)$, swapping the two coordinates); (iii) in line 1948, for $1 \le t, j \le n$, $\Vert X _ {nt}\Vert _ 2 = \sqrt{1 + (t/n)^2} \le \sqrt{2}$, so the Frobenius/spectral norm of the outer product satisfies $\Vert X _ {nt}X _ {nj}'\Vert = \Vert X _ {nt}\Vert _ 2 \Vert X _ {nj}\Vert _ 2 \le \sqrt{2}\cdot\sqrt{2} = 2$ (rather than $\sqrt{2}$!), giving the rigorous bound $\big\Vert\mathop{\mathrm{var}}\nolimits\big[n^{-1/2}\sum _ {t=1}^n X _ {nt}u _ t\big]\big\Vert \le \frac{1}{n}\sum _ {t=1}^n \sum _ {j=1}^n 2\vert\gamma _ u(t - j)\vert \le 2\sum _ {\ell=-\infty}^\infty \vert\gamma _ u(\ell)\vert \lt \infty$, which proves $n^{-1/2}\sum _ {t=1}^n X _ {nt}u _ t = O _ p(1)$ by Chebyshev's inequality! (3) *Invertibility of the limit design matrix and detrending consistency*: By `Theorem 14.36` ($r = 1, 2$),

$$
    𝑴 _ n := \begin{pmatrix} 1 & n^{-2}\sum _ {t=1}^n t \cr n^{-2}\sum _ {t=1}^n t & n^{-3}\sum _ {t=1}^n t^2 \end{pmatrix} \to 𝑴 := \begin{pmatrix} 1 & 1/2 \cr 1/2 & 1/3 \end{pmatrix} ,
$$

which has $\det(𝑴) = \frac{1}{3} - \frac{1}{4} = \frac{1}{12} \gt 0$ and explicit inverse

$$
    𝑴^{-1} = \begin{pmatrix} 4 & -6 \cr -6 & 12 \end{pmatrix}
$$

(for $n \ge 2$, $\det(𝑴 _ n) = \frac{n^2 - 1}{12 n^2} \gt 0$ is also strictly positive in every finite sample!). Hence $\sqrt{n}𝑫 _ n(\widehat{\beta} - \beta) = 𝑴 _ n^{-1}\big(n^{-1/2}\sum _ {t=1}^n X _ {nt}u _ t\big) = O _ p(1)$ (and under `Theorem 14.15` / functional CLT in Chapter 16, converges in distribution to

$$
    \mathrm{N}\big(0, \Omega _ u \begin{pmatrix} 4 & -6 \cr -6 & 12 \end{pmatrix}\big)
$$

), implying $\widehat{\beta} _ 0 - \beta _ 0 = O _ p(n^{-1/2})$, $\widehat{\beta} _ 1 - \beta _ 1 = O _ p(n^{-3/2})$, and uniform residual consistency $\max _ {1 \le t \le n} \vert\widehat{u} _ t - u _ t\vert \le \vert\widehat{\beta} _ 0 - \beta _ 0\vert + n\vert\widehat{\beta} _ 1 - \beta _ 1\vert = O _ p(n^{-1/2}) \xrightarrow{p} 0$!

**Note.** Derived directly in Section 14.42 using diagonal rate-scaling matrix D_n = diag(1, n), Theorem 14.36, and the mixing covariance bound. Section 14.42 Time Trends. Source passage: Ch_14/Ch_14.md, lines 1954-1960; proof lines 1876-1883, 1889-1952; manuscript p. 492-493.

**Note (references).** (1) Hamilton, James D. (1994) *Time Series Analysis*, Princeton University Press. · [DOI 10.1515/9780691218632](https://doi.org/10.1515/9780691218632)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/TrendRegression.lean#L146-L260)
