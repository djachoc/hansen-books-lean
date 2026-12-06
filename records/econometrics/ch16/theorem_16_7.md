[Econometrics: records](../README.md) / [`ch16`](README.md)

### Theorem 16.7

**Depends on:** Theorem 16.2, Theorem 16.4, Definition 16.4, Theorem 16.6, Theorem 14.9, Theorem 15.2

**Regime.** Stationary short-memory process $Z _ t$ satisfying the conditions of Theorem 16.4 with cumulative sum $S _ t = \sum _ {i=1}^t Z _ i$.

**Delivers.** Weak convergence $n^{-1} \sum _ {t=1}^{n-1} S _ t Z _ {t+1}' \xrightarrow{d} \int _ 0^1 B dB' + \Lambda$, where $B(r)$ has long-run covariance $\Omega = \Sigma + \Lambda + \Lambda'$ and $\Lambda = \sum _ {j=1}^\infty 𝔼[Z _ {t-j} Z _ t']$ is the one-sided autocovariance sum.

**Statement.**
**Theorem 16.7** If $Z _ {t}$ satisfies the conditions of Theorem 16.4 and $S _ {t}=\sum _ {i=1}^{t} Z _ {t}$ then

$$
    \frac{1}{n} \sum _ {t=1}^{n-1} S _ {t} Z _ {t+1}^{\prime} \underset{d}{\longrightarrow} \int _ {0}^{1} B d B^{\prime}+\Lambda
$$

where $B(r)$ is a Brownian motion with covariance matrix $\Omega=\Sigma+\Lambda+\Lambda^{\prime}, \Sigma=$ $𝔼\left[Z _ {t} Z _ {t}^{\prime}\right]$, and $\Lambda=\sum _ {j=1}^{\infty} 𝔼\left[Z _ {t-j} Z _ {t}^{\prime}\right]$.

**Proof.**
$Z _ {t}$ has the Wold decomposition $Z _ {t}=\Theta(\mathrm{L}) e _ {t}$. We add the additional assumption that $e _ {t}$ is a MDS to simplify the proof. By the Beveridge-Nelson decomposition $Z _ {t}=\xi _ {t}+U _ {t}-U _ {t-1}$ where $\xi _ {t}=\Theta(1) e _ {t}$ and $U _ {t}=\Theta^{\ast}(\mathrm{\nobreakspace L}) e _ {t}$. Then

$$
    \begin{aligned}
    \frac{1}{n} \sum _ {t=1}^{n} S _ {t-1} Z _ {t}^{\prime} & =\frac{1}{n} \sum _ {t=1}^{n} S _ {t-1} \xi _ {t}^{\prime}+\frac{1}{n} \sum _ {t=1}^{n} S _ {t-1} U _ {t}^{\prime}-\frac{1}{n} \sum _ {t=1}^{n} S _ {t-1} U _ {t-1}^{\prime} \cr
    & =\frac{1}{n} \sum _ {t=1}^{n} S _ {t-1} \xi _ {t}^{\prime}-\frac{1}{n} \sum _ {t=1}^{n-1} Z _ {t} U _ {t}^{\prime}+o _ {p}(1) .
    \end{aligned}
$$

The first term converges to $\int _ {0}^{1} B d B^{\prime}$ by Theorem 16.6. The Brownian motion has covariance matrix equal to the long-run variance of $Z _ {t}$, which is $\Omega$. The second term converges in probability to $𝔼\left[Z _ {t} U _ {t}^{\prime}\right]$. Making the substitutions $U _ {t}=\xi _ {t+1}+U _ {t+1}-Z _ {t+1}$ and $𝔼\left[Z _ {t} \xi _ {t+1}^{\prime}\right]=0$ this can be written as

$$
    \begin{aligned}
    𝔼\left[Z _ {t} U _ {t}^{\prime}\right] & =𝔼\left[Z _ {t} \xi _ {t+1}^{\prime}\right]+𝔼\left[Z _ {t} U _ {t+1}^{\prime}\right]-𝔼\left[Z _ {t} Z _ {t+1}^{\prime}\right] \cr
    & =𝔼\left[Z _ {t} U _ {t+1}^{\prime}\right]-𝔼\left[Z _ {t} Z _ {t+1}^{\prime}\right] \cr
    & =𝔼\left[Z _ {t} U _ {t+2}^{\prime}\right]-𝔼\left[Z _ {t} Z _ {t+2}^{\prime}\right]-𝔼\left[Z _ {t} Z _ {t+1}^{\prime}\right] \cr
    & =\cdots \cr
    & =-\sum _ {j=1}^{\infty} 𝔼\left[Z _ {t} Z _ {t+j}^{\prime}\right]=-\sum _ {j=1}^{\infty} 𝔼\left[Z _ {t-j} Z _ {t}^{\prime}\right]=-\Lambda .
    \end{aligned}
$$

The third line makes the substitutions $U _ {t+1}=\xi _ {t+2}+U _ {t+2}-Z _ {t+2}$ and $𝔼\left[Z _ {t} \xi _ {t+2}^{\prime}\right]=0$, and the substitutions are repeated until infinity. We have shown the result as claimed.

**Note (printed slip).** The statement prints $S _ t = \sum _ {i=1}^t Z _ t$ with summand subscript $t$ instead of the summation index $i$; read $S _ t = \sum _ {i=1}^t Z _ i$.

**Note (addendum).** Mathematical completion: Because `Theorem 16.4` assumes $(Z _ {t})$ is a strictly stationary $\alpha$-mixing sequence ($𝔼\Vert Z _ {t}\Vert^{r} \lt \infty$, $\sum _ {\ell=1}^{\infty}\alpha(\ell)^{1 - 2/r} \lt \infty$, $r \gt 2$) and its linear Wold innovations $e _ {t}$ in `Theorem 15.2` are merely uncorrelated white noise rather than an MDS, the printed proof covers only a special subcase. The scalar and vector derivations follow. (i) *Exact summation-by-parts identity (*$m = 1$*, and symmetric part for* $m \ge 1$): Since $S _ {t+1} = S _ {t} + Z _ {t+1}$ with $S _ {0} = 0$, expanding $S _ {t+1}S _ {t+1}^{\prime} - S _ {t}S _ {t}^{\prime} = S _ {t}Z _ {t+1}^{\prime} + Z _ {t+1}S _ {t}^{\prime} + Z _ {t+1}Z _ {t+1}^{\prime}$ and summing $t = 0, \dots, n - 1$ gives the *exact finite-sample identity* $\frac{1}{n}\sum _ {t=1}^{n-1}(S _ {t}Z _ {t+1}^{\prime} + Z _ {t+1}S _ {t}^{\prime}) = \frac{1}{n}S _ {n}S _ {n}^{\prime} - \frac{1}{n}\sum _ {t=1}^{n}Z _ {t}Z _ {t}^{\prime}$. By `Theorem 16.4` at time ${1}$, $n^{-1/2}S _ {n} \xrightarrow{d} B(1)$, so $n^{-1}S _ {n}S _ {n}^{\prime} \xrightarrow{d} B(1)B(1)^{\prime}$, while strict stationarity and ergodicity (implied by $\alpha(\ell) \to 0$) give $n^{-1}\sum _ {t=1}^{n}Z _ {t}Z _ {t}^{\prime} \xrightarrow{p} \Sigma$ by `Theorem 14.9`. When $m = 1$ ($\Omega = \omega^{2} = \sigma _ {Z}^{2} + 2\lambda$, $\lambda = \sum _ {j=1}^{\infty}𝔼[Z _ {t-j}Z _ {t}]$), dividing by ${2}$ and applying Slutsky and `Theorem 16.8` yields $\frac{1}{n}\sum _ {t=1}^{n-1}S _ {t}Z _ {t+1} = \frac{1}{2}(n^{-1}S _ {n}^{2} - n^{-1}\sum _ {t=1}^{n}Z _ {t}^{2}) \xrightarrow{d} \frac{1}{2}(\omega^{2}W(1)^{2} - \sigma _ {Z}^{2}) = \frac{1}{2}\omega^{2}(W(1)^{2} - 1) + \frac{1}{2}(\omega^{2} - \sigma _ {Z}^{2}) = \omega^{2}\int _ {0}^{1}W(r)\thinspace dW(r) + \lambda = \int _ {0}^{1}B\thinspace dB + \lambda$ directly! (ii) *Vector proof under the stated mixing assumption.* Let $ℱ _ t=\sigma(Z _ s:s\le t)$ and $G _ t=\sum _ {\ell\ge1}𝔼[Z _ {t+\ell}\mid ℱ _ t]$. Applying the mixing covariance inequality to the sign of each conditional forecast gives an $L^1$ bound proportional to $\alpha(\ell)^{1-2/r}$, so the series converges in $L^1$ and almost surely. The same mixing estimate against a past coordinate of $Z _ t$ gives $\sum _ {\ell\ge1}𝔼\vert Z _ {t,i}𝔼[Z _ {t+\ell,j}\mid ℱ _ t]\vert\lt\infty$. Thus $G _ t$ is stationary and each coordinate product $Z _ {t,i}G _ {t,j}$ is integrable. The tower property gives $𝔼[M _ t\mid ℱ _ {t-1}]=0$ for $M _ t=Z _ t+G _ t-G _ {t-1}$. To show $M _ t\in L^2$, work coordinatewise with $\phi _ C(x)=\max _ {\vert a\vert\le C}(2ax-a^2)$. The nonnegative gap $\phi _ C(Z _ t+G _ t)-\phi _ C(G _ {t-1})-\phi _ C'(G _ {t-1})M _ t$ tends to $M _ t^2$. Its expected value is uniformly bounded by $2𝔼(Z _ t^2+\vert Z _ tG _ t\vert)$ using stationarity of $G$, conditional centering of $M _ t$, and the clipped-square increment bound. Fatou's lemma gives the required second moment, uniform in $t$ by stationarity. Summation by parts gives $n^{-1}\sum _ {t=0}^{n-1}S _ t Z _ {t+1}'=n^{-1}\sum _ {t=0}^{n-1}S _ t M _ {t+1}'+n^{-1}\sum _ {t=1}^{n} Z _ t G _ t'-n^{-1}S _ nG _ n'$. The second term converges by ergodicity to $𝔼[Z _ tG _ t']=\sum _ {\ell\ge1}𝔼[Z _ tZ _ {t+\ell}']=\Lambda$. The last term vanishes because $S _ n/\sqrt n$ is tight and $G _ n/\sqrt n$ converges to zero in probability. For the martingale term, first freeze $S _ t/\sqrt n$ on a finite left-endpoint mesh. The martingale second-moment estimate with a predictable stoppage, together with equicontinuity in probability of the normalized partial-sum path, controls the mesh error. For each fixed mesh the endpoint differences between the partial sums of $M _ t$ and $Z _ t$ vanish after division by $\sqrt n$ by the $L^1$ bound on $G _ t$. The partial-sum functional limit gives the corresponding Brownian left-endpoint sum jointly with the path. Refining the mesh gives the Brownian forward integral and hence the joint limit with $\Lambda$. This argument uses the stated $\alpha$ summability even when the linear Wold innovations lack the martingale-difference property.

**Note.** In the proof in Section 16.22, the author adds the simplifying assumption that the Wold innovations $e _ t$ of $Z _ t = \Theta(\mathrm{L}) e _ t$ form a martingale difference sequence and applies the Beveridge-Nelson decomposition. Section 16.8 Stochastic Integrals. Source passage: Ch_16/Ch_16.md, lines 425-431; proof lines 1399-1420; manuscript p. 560.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/MixingForwardLimit.lean#L175-L198)
