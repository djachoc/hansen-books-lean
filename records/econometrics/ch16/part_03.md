[Econometrics: records](../README.md) / [`ch16`](../ch16.md) / part 3 of 8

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

---

### Theorem 16.8

**Depends on:** Definition 16.1, Definition 16.4

**Regime.** Scalar standard Brownian motion $W(r)$ on $[0, 1]$.

**Delivers.** Itô's integral identity $\int _ 0^1 W dW = \frac{1}{2}(W(1)^2 - 1)$.

**Statement.**
**Theorem 16.8 Itô's Integral** $\int _ {0}^{1} W d W=\frac{1}{2}\left(W(1)^{2}-1\right)$.

**Proof.**
By the definition of the stochastic integral

$$
    \int _ {0}^{1} W d W=\mathop{\mathrm{plim}}\nolimits _ {N \rightarrow \infty} \sum _ {i=0}^{N-1} W\left(\frac{i}{N}\right)\left(W\left(\frac{i+1}{N}\right)-W\left(\frac{i}{N}\right)\right) . \qquad (16.26)
$$

Take any positive integer $N$ and any $j\lt N$. Observe that

$$
    W\left(\frac{j+1}{N}\right)=W\left(\frac{j}{N}\right)+\left(W\left(\frac{j+1}{N}\right)-W\left(\frac{j}{N}\right)\right) .
$$

Squaring we obtain

$$
    W\left(\frac{j+1}{N}\right)^{2}-W\left(\frac{j}{N}\right)^{2}=2 W\left(\frac{j}{N}\right)\left(W\left(\frac{j+1}{N}\right)-W\left(\frac{j}{N}\right)\right)+\frac{1}{N} \chi _ {j N} .
$$

where $\chi _ {j N}=N\left(W\left(\frac{j+1}{N}\right)-W\left(\frac{j}{N}\right)\right)^{2}$. Notice that $\chi _ {j N}$ are i.i.d. across $j$, distributed as $\chi _ {1}^{2}$, and have expectation 1. Summing over $j=0$ to $N-1$ we obtain

$$
    W(1)^{2}=2 \sum _ {i=0}^{N-1} W\left(\frac{i}{N}\right)\left(W\left(\frac{i+1}{N}\right)-W\left(\frac{i}{N}\right)\right)+\frac{1}{N} \sum _ {i=0}^{N-1} \chi _ {i N}^{2} .
$$

Rewriting

$$
    \sum _ {i=0}^{N-1} W\left(\frac{i}{N}\right)\left(W\left(\frac{i+1}{N}\right)-W\left(\frac{i}{N}\right)\right)=\frac{1}{2}\left(W(1)^{2}-\frac{1}{N} \sum _ {i=0}^{N-1} \mkern0mu \chi _ {i N}^{2}\right) .
$$

By (16.26), $\int _ {0}^{1} W d W$ is the probability limit of the right side. By the WLLN this is $\frac{1}{2}\left(W(1)^{2}-1\right)$ as claimed.

**Note (printed slip).** In the proof, after defining $\chi _ {jN} = N(W((j+1)/N) - W(j/N))^2 \sim \chi _ 1^2$, the two summed displays print $\chi _ {iN}^2$ with an extraneous exponent ${2}$; read $\chi _ {iN}$.

**Note (addendum).** Mathematical completion: Both sides of $\int _ {0}^{1}W\thinspace dW = \frac{1}{2}(W(1)^{2} - 1)$ live on the same probability space, and convergence holds in $L^{2}(\Omega)$ as well as in probability (and $ℙ$-a.s. along dyadic grids $N = 2^{k}$): writing $\chi _ {iN} := N(W((i+1)/N) - W(i/N))^{2}$ (correcting the extraneous exponent ${2}$ in $\chi _ {iN}^{2}$), independent Gaussian increments $W((i+1)/N) - W(i/N) \stackrel{\text{i.i.d.}}{\sim} \mathrm{N}(0, 1/N)$ imply $\chi _ {iN} \stackrel{\text{i.i.d.}}{\sim} \chi _ {1}^{2}$ with $𝔼[\chi _ {iN}] = 1$ and $\mathop{\mathrm{var}}\nolimits(\chi _ {iN}) = 2$, so $𝔼\bigl[\bigl(\frac{1}{N}\sum _ {i=0}^{N-1}\chi _ {iN} - 1\bigr)^{2}\bigr] = \frac{2}{N} \to 0$ as $N \to \infty$. Since `Definition 16.4` defines $\int _ {0}^{1}W\thinspace dW$ as the unique probability limit of $I _ {N} := \sum _ {i=0}^{N-1}W(i/N)(W((i+1)/N) - W(i/N)) = \frac{1}{2}\bigl(W(1)^{2} - \frac{1}{N}\sum _ {i=0}^{N-1}\chi _ {iN}\bigr)$ (using $W(0) = 0$) and probability limits are unique up to $ℙ$-null sets, $\int _ {0}^{1}W\thinspace dW = \frac{1}{2}(W(1)^{2} - 1)$ holds $ℙ$-almost surely (Davidson (1994, Theorem 30.12)). Notice the $-1/2$ Itô correction relative to ordinary deterministic calculus ($\int _ {0}^{1}w(r)\thinspace dw(r) = \frac{1}{2}w(1)^{2}$ for $w \in C^{1}$ with $w(0) = 0$): it ensures $𝔼[\int _ {0}^{1}W\thinspace dW] = \frac{1}{2}(𝔼[W(1)^{2}] - 1) = 0$ and makes $\int _ {0}^{1}W\thinspace dW = \frac{1}{2}(\chi _ {1}^{2} - 1)$ right-skewed (positive skewness), with most of its mass below ${0}$ ($ℙ(\int _ {0}^{1}W\thinspace dW \lt 0) = ℙ(\vert W(1)\vert \lt 1) = 2\Phi(1) - 1 \approx 0.6827 \gt 1/2$).

**Note.** Section 16.9 Estimation of an AR(1). Source passage: Ch_16/Ch_16.md, lines 461-461; proof lines 1422-1452; manuscript p. 561.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/BrownianQuadraticVariation.lean#L149-L221)

---

### Theorem 16.9

**Depends on:** Theorem 16.1, Theorem 16.6, Theorem 16.8

**Regime.** Random walk $Y _ t = \alpha Y _ {t-1} + e _ t$ with $\alpha = 1$ and strictly stationary, ergodic martingale difference innovations $(e _ t, ℱ _ t)$ with finite variance $\sigma^2$.

**Delivers.** Super-consistent $O _ p(n^{-1})$ rate and Dickey-Fuller coefficient limit distribution $n(\widehat{\alpha} - 1) \xrightarrow{d} (\int _ 0^1 W dW) / (\int _ 0^1 W^2)$ for the OLS estimator without intercept.

**Statement.**
**Theorem 16.9 Dickey-Fuller Coefficient Distribution** If $Y _ {t}=\alpha Y _ {t-1}+e _ {t}$ with $\alpha=1$, and $\left(e _ {t}, ℱ _ {t}\right)$ is a strictly stationary and ergodic martingale difference sequence with a finite variance, then

$$
    n(\widehat{\alpha}-1) \underset{d}{\rightarrow} \frac{\int _ {0}^{1} W d W}{\int _ {0}^{1} W^{2}} .
$$

**Proof.**
Consider least squares estimation of the AR(1) parameter $\alpha$ in the model $Y _ {t}=\alpha Y _ {t-1}+e _ {t}$. The centered estimator is $\widehat{\alpha}-\alpha=\left(\sum _ {t=1}^{n-1} \mkern0mu Y _ {t}^{2}\right)^{-1}\left(\sum _ {t=1}^{n-1} Y _ {t} e _ {t+1}\right)$. We use the scaling

$$
    n(\widehat{\alpha}-\alpha)=\frac{\frac{1}{n} \sum _ {t=1}^{n-1} Y _ {t} e _ {t+1}}{\frac{1}{n^{2}} \sum _ {t=1}^{n-1} Y _ {t}^{2}} .
$$

We examine the denominator and numerator separately under the assumption $\alpha=1$.

Similarly to our analysis of the sample mean the denominator can be written as an integral. Thus

$$
    \frac{1}{n^{2}} \sum _ {t=1}^{n-1} Y _ {t}^{2}=\frac{1}{n} \sum _ {t=1}^{n-1}\left(\frac{1}{n^{1 / 2}} Y _ {t}\right)^{2}=\int _ {0}^{1} Z _ {n}(r)^{2} d r \underset{d}{\longrightarrow} \int _ {0}^{1} B(r)^{2} d r=\sigma^{2} \int _ {0}^{1} W(r)^{2} d r .
$$

The convergence is by the continuous mapping theorem ${ }^{4}$. The final equality recognizes that if $B(r)$ has variance $\sigma^{2}$ then $B(r)^{2}=\sigma^{2} W(r)^{2}$ where $W(r)$ is standard Brownian motion. For conciseness we often write the final integral as $\int _ {0}^{1} W^{2}$.

For the numerator we appeal to Theorem 16.6.

$$
    \frac{1}{n} \sum _ {t=1}^{n-1} Y _ {t} e _ {t+1}=\int _ {0}^{1} Z _ {n} d S _ {n} \underset{d}{\longrightarrow} \int _ {0}^{1} B d B=\sigma^{2} \int _ {0}^{1} W d W .
$$

This limiting stochastic integral is quite famous. It is known as Itô's integral.

Returning to the least squares estimation problem we have shown that when $\alpha=1$

$$
    n(\widehat{\alpha}-1) \underset{d}{\longrightarrow} \frac{\frac{\sigma^{2}}{2}\left(W(1)^{2}-1\right)}{\sigma^{2} \int _ {0}^{1} W^{2}}=\frac{\int _ {0}^{1} W d W}{\int _ {0}^{1} W^{2}} .
$$

**Note (addendum).** Mathematical completion: Two implicit hypotheses and a joint-convergence step are required for formal verification: (1) *Strict positivity* $\sigma^{2} = 𝔼[e _ {t}^{2}] \gt 0$ *and finite initial condition* $Y _ {0}$: If $\sigma^{2} = 0$ (with $Y _ {0} = 0$), then $Y _ {t} = 0$ a.s. for all $t$ and $\widehat{\alpha} = 0/0$ is undefined; when $\sigma^{2} \gt 0$, $\int _ {0}^{1}W(r)^{2}\thinspace dr \gt 0$ holds $ℙ$-a.s. (if $\int _ {0}^{1}W(r)^{2}\thinspace dr = 0$ for a continuous path $W$, then $W \equiv 0$ on $[0, 1]$, which has probability ${0}$ since $W(1) \sim \mathrm{N}(0, 1){}$), so $\sum _ {t=1}^{n-1}Y _ {t}^{2} \gt 0$ holds with probability approaching ${1}$ (also assume $n \ge 2$ and $Y _ {0}$ is $ℱ _ {0}$-measurable and finite a.s.). (2) *Joint convergence of numerator and denominator*: Separate marginal convergence of $A _ {n} := n^{-1}\sum _ {t=1}^{n-1}Y _ {t}e _ {t+1}$ and $B _ {n} := n^{-2}\sum _ {t=1}^{n-1}Y _ {t}^{2}$ does *not* by itself justify $A _ {n}/B _ {n} \xrightarrow{d} A/B$ without *joint* convergence $(A _ {n}, B _ {n}) \xrightarrow{d} (\sigma^{2}\int _ {0}^{1}W\thinspace dW,\thinspace \sigma^{2}\int _ {0}^{1}W^{2})$. Joint convergence follows cleanly without extra machinery from the exact algebraic identity $Y _ {t+1}^{2} - Y _ {t}^{2} = 2Y _ {t}e _ {t+1} + e _ {t+1}^{2}$, which sums to $A _ {n} = \frac{1}{2}\bigl(\frac{1}{n}Y _ {n}^{2} - \frac{1}{n}Y _ {1}^{2} - \frac{1}{n}\sum _ {t=1}^{n-1}e _ {t+1}^{2}\bigr) = \frac{1}{2}Z _ {n}(1)^{2} - \frac{1}{2n}\sum _ {t=2}^{n}e _ {t}^{2} + o _ {p}(1)$: since $Z _ {n} \xrightarrow{d} \sigma W$ in $\ell^{\infty}([0, 1])$ (`Theorem 16.1`) makes $(Z _ {n}(1)^{2}, \int _ {0}^{1}Z _ {n}(r)^{2}\thinspace dr) \xrightarrow{d} (\sigma^{2}W(1)^{2}, \sigma^{2}\int _ {0}^{1}W(r)^{2}\thinspace dr)$ jointly by the CMT, and the ergodic theorem (`Theorem 14.9`) gives $\frac{1}{n}\sum _ {t=2}^{n}e _ {t}^{2} \xrightarrow{p} \sigma^{2}$ (deterministic constant!), Slutsky's theorem (`Theorem 6.7`) yields joint convergence $(A _ {n}, B _ {n}) \xrightarrow{d} \bigl(\frac{\sigma^{2}}{2}(W(1)^{2} - 1),\thinspace \sigma^{2}\int _ {0}^{1}W^{2}\bigr)$, and `Theorem 16.8` plus the ratio CMT on $ℝ \times (0, \infty)$ complete the proof (Dickey and Fuller (1979)). Note two pivotal extensions: if $e _ {t}$ is serially correlated satisfying `Theorem 16.4` with $\omega^{2} = \sigma _ {e}^{2} + 2\lambda \gt 0$, `Theorem 16.7` adds a non-pivotal nuisance bias $n(\widehat{\alpha} - 1) \xrightarrow{d} (\int _ {0}^{1}W\thinspace dW + \lambda/\omega^{2})/(\int _ {0}^{1}W^{2})$ (Phillips (1987a, Theorem 3.1)); and under local-to-unity sequences $\alpha _ {n} = 1 + c/n$ ($c \in ℝ$), $n(\widehat{\alpha} - 1) \xrightarrow{d} c + (\int _ {0}^{1}J _ {c}\thinspace dW)/(\int _ {0}^{1}J _ {c}^{2})$ where $J _ {c}(r) = \int _ {0}^{r}e^{c(r-s)}\thinspace dW(s)$ is an Ornstein–Uhlenbeck process (Phillips (1987b, Theorem 1)).

**Note.** Derived in Section 16.9 before the theorem box by combining the continuous mapping theorem for $n^{-2}\sum Y _ t^2$ with Theorem 16.6 and Theorem 16.8 for $n^{-1}\sum Y _ t e _ {t+1}$. The commentary names this limit law the Dickey-Fuller Distribution and notes its negative mean and median (downward finite-sample bias when $\alpha = 1$). Section 16.9 Estimation of an AR(1). Source passage: Ch_16/Ch_16.md, lines 475-479; proof lines 437-459, 469-473; manuscript p. 561.

**Note (references).** (1) Dickey, David A. and Wayne A. Fuller (1979): “Distribution of the estimators for autoregressive time series with a unit root,” *Journal of the American Statistical Association*, 74, 427-431. · [DOI 10.1080/01621459.1979.10482531](https://doi.org/10.1080/01621459.1979.10482531) (2) Phillips, Peter C. B. (1987a): “Time series regression with a unit root,” *Econometrica*, 55, 277-301. · [DOI 10.2307/1913237](https://doi.org/10.2307/1913237) (3) Phillips, Peter C. B. (1987b): “Towards a unified asymptotic theory for autoregression,” *Biometrika*, 74, 535-547. · [DOI 10.1093/biomet/74.3.535](https://doi.org/10.1093/biomet/74.3.535)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/DickeyFullerCoefficientLimit.lean#L226-L240)

---

### Theorem 16.10

**Depends on:** Theorem 16.9, Theorem 14.9

**Regime.** Random walk $Y _ t = Y _ {t-1} + e _ t$ under the assumptions of Theorem 16.9, estimated by OLS without intercept.

**Delivers.** Dickey-Fuller T limit distribution $T = (\widehat{\alpha} - 1) / s(\widehat{\alpha}) \xrightarrow{d} (\int _ 0^1 W dW) / (\int _ 0^1 W^2)^{1/2}$ for the classical homoskedastic t-ratio.

**Statement.**
**Theorem 16.10 Dickey-Fuller T Distribution** Under the assumptions of Theorem 16.9

$$
    T=\frac{\widehat{\alpha}-1}{s(\widehat{\alpha})} \underset{d}{\longrightarrow} \frac{\int _ {0}^{1} W d W}{\left(\int _ {0}^{1} W^{2}\right)^{1 / 2}} .
$$

**Proof.**


$$
    \widehat{\sigma}^{2}=\frac{1}{n} \sum _ {t=1}^{n-1} \widehat{e} _ {t+t}^{2}=\frac{1}{n} \sum _ {t=1}^{n-1} e _ {t+t}^{2}-\frac{1}{n} \frac{\left(\frac{1}{n} \sum _ {t=1}^{n-1} Y _ {t} e _ {t+1}\right)^{2}}{\frac{1}{n^{2}} \sum _ {t=1}^{n-1} Y _ {t}^{2}}=\frac{1}{n} \sum _ {t=1}^{n-1} e _ {t+t}^{2}+o _ {p}(1) \underset{p}{\longrightarrow} \sigma^{2} .
$$

Then

$$
    T=\frac{\frac{1}{n} \sum _ {t=1}^{n-1} Y _ {t} e _ {t+1}}{\left(\frac{1}{n^{2}} \sum _ {t=1}^{n-1} \mkern0mu Y _ {t}^{2}\right)^{1 / 2} \widehat{\sigma}} \underset{d}{\longrightarrow} \frac{\sigma^{2} \int _ {0}^{1} W d W}{\left(\sigma^{2} \int _ {0}^{1} W^{2}\right)^{1 / 2} \sigma}=\frac{\int _ {0}^{1} W d W}{\left(\int _ {0}^{1} W^{2}\right)^{1 / 2}} .
$$

**Note (printed slip).** In the proof's variance-consistency display, the summands print $\widehat{e} _ {t+t}^2$ and $e _ {t+t}^2$ (twice) with subscript $t+t$; read $\widehat{e} _ {t+1}^2$ and $e _ {t+1}^2$.

**Note (addendum).** Mathematical completion: Assume $\sigma^{2} = 𝔼[e _ {t}^{2}] \gt 0$ and $ℱ _ {0}$-measurable finite $Y _ {0}$ as in `Theorem 16.9` (noting also that whether the OLS variance estimator divides by $n$, $n - 1$, or $n - 2$ for the $n - 1$ effective observations $t = 2, \dots, n$, the ratio to $n$ tends to ${1}$, so $s(\widehat{\alpha}) = \widehat{\sigma}(\sum _ {t=1}^{n-1}Y _ {t}^{2})^{-1/2}(1 + o(1))$ has identical limit). Because $\widehat{\sigma}^{2} = \frac{1}{n}\sum _ {t=1}^{n-1}e _ {t+1}^{2} - \frac{1}{n}\frac{(n^{-1}\sum _ {t=1}^{n-1}Y _ {t}e _ {t+1})^{2}}{n^{-2}\sum _ {t=1}^{n-1}Y _ {t}^{2}} = \sigma^{2} + o _ {p}(1) - n^{-1}O _ {p}(1) \xrightarrow{p} \sigma^{2} \gt 0$ (by `Theorem 14.9` and `Theorem 16.9`) converges in probability to a strictly positive *constant*, Slutsky's theorem (`Theorem 6.7`) combines $\widehat{\sigma} \xrightarrow{p} \sigma$ with the *joint* convergence $\bigl(n^{-1}\sum _ {t=1}^{n-1}Y _ {t}e _ {t+1},\thinspace n^{-2}\sum _ {t=1}^{n-1}Y _ {t}^{2}\bigr) \xrightarrow{d} \bigl(\sigma^{2}\int _ {0}^{1}W\thinspace dW,\thinspace \sigma^{2}\int _ {0}^{1}W^{2}\bigr)$ established in `Theorem 16.9` and $\int _ {0}^{1}W^{2} \gt 0$ a.s. to give $T \xrightarrow{d} (\int _ {0}^{1}W\thinspace dW)/(\int _ {0}^{1}W^{2})^{1/2}$. Crucially, conditional heteroskedasticity ($𝔼[e _ {t}^{2} \mid ℱ _ {t-1}] \ne \sigma^{2}$) leaves this limit completely pivotal provided $(e _ {t}, ℱ _ {t})$ is a strictly stationary, ergodic MDS with $0 \lt \sigma^{2} \lt \infty$; by contrast, when $e _ {t}$ is serially correlated (`Theorem 16.4` with $\omega^{2} = \sigma _ {e}^{2} + 2\lambda \gt 0$, ${\lambda \ne 0}$), $T \xrightarrow{d} \frac{\omega}{\sigma _ {e}}\frac{\int _ {0}^{1}W\thinspace dW}{\left(\int _ {0}^{1}W^{2}\right)^{1/2}} + \frac{\lambda}{\omega\sigma _ {e}\left(\int _ {0}^{1}W^{2}\right)^{1/2}}$ becomes non-pivotal, which Phillips and Perron (1988, Equations (6)–(8)) remove nonparametrically via $Z _ {\alpha} := n(\widehat{\alpha} - 1) - \widehat{\lambda}/\bigl(n^{-2}\sum _ {t=1}^{n-1}Y _ {t}^{2}\bigr)$ and $Z _ {t} := (\widehat{\sigma}/\widehat{\omega})T - \widehat{\lambda}/\bigl[\widehat{\omega}\bigl(n^{-2}\sum _ {t=1}^{n-1}Y _ {t}^{2}\bigr)^{1/2}\bigr]$ using a consistent HAC estimator $\widehat{\omega}^{2} = \widehat{\sigma}^{2} + 2\widehat{\lambda} \xrightarrow{p} \omega^{2}$.

**Note.** The commentary names this limit law the Dickey-Fuller T distribution. Section 16.9 Estimation of an AR(1). Source passage: Ch_16/Ch_16.md, lines 487-491; proof lines 1454-1466; manuscript p. 562.

**Note (references).** (1) Phillips, Peter C. B. and Pierre Perron (1988): “Testing for a unit root in time series regression,” *Biometrika*, 75, 335-346. · [DOI 10.1093/biomet/75.2.335](https://doi.org/10.1093/biomet/75.2.335)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/DickeyFullerTLimit.lean#L201-L283)

---

### Theorem 16.11

**Depends on:** Definition (16.7 demeaned and detrended Brownian motions and Brownian bridge), Theorem 16.5, Theorem 16.6, Theorem 16.9, Theorem 16.10, Theorem 3.5

**Regime.** Random walk $Y _ t = Y _ {t-1} + e _ t$ under the assumptions of Theorem 16.9, estimated by OLS in an AR(1) with an intercept or with an intercept and linear time trend.

**Delivers.** Dickey-Fuller coefficient and t-ratio limit distributions with demeaned standard Brownian motion $W^\ast$ (fitted intercept) and detrended standard Brownian motion $W^{\ast\ast}$ (fitted intercept and linear trend).

**Statement.**
**Theorem 16.11** Under the assumptions of Theorem 16.9, for the case of an estimated AR(1) with an intercept

$$
    \begin{gathered}
    n(\widehat{\alpha}-1) \underset{d}{\longrightarrow} \frac{\int _ {0}^{1} W^{\ast} d W}{\int _ {0}^{1} W^{\ast 2}} \cr
    T \underset{d}{\longrightarrow} \frac{\int _ {0}^{1} W^{\ast} d W}{\left(\int _ {0}^{1} W^{\ast 2}\right)^{1 / 2}} .
    \end{gathered}
$$

For the case of an estimated AR(1) with an intercept and linear time trend

$$
    \begin{gathered}
    n(\widehat{\alpha}-1) \underset{d}{\longrightarrow} \frac{\int _ {0}^{1} W^{\ast \ast} d W}{\int _ {0}^{1} W^{\ast \ast 2}} \cr
    T \underset{d}{\longrightarrow} \frac{\int _ {0}^{1} W^{\ast \ast} d W}{\left(\int _ {0}^{1} W^{\ast \ast 2}\right)^{1 / 2}} .
    \end{gathered}
$$

**Proof.**
Suppose that $Y _ {t}$ is a random walk and we estimate an AR(1) model with an intercept. The estimated model is $Y _ {t}=\mu+\alpha Y _ {t-1}+e _ {t}$. By the Frisch-Waugh-Lovell Theorem (Theorem 3.5) the least squares estimator $\widehat{\alpha}$ of $\alpha$ can be written as the simple regression using the demeaned series $Y _ {t}^{\ast}$. That is, the normalized estimator is

$$
    n(\widehat{\alpha}-1)=\frac{\frac{1}{n} \sum _ {t=1}^{n-1} Y _ {t}^{\ast} e _ {t+1}}{\frac{1}{n^{2}} \sum _ {t=1}^{n-1} Y _ {t}^{\ast 2}}
$$

where $Y _ {t}^{\ast}=Y _ {t}-\bar{Y}$ with $\bar{Y}=\frac{1}{n} \sum _ {t=1}^{n-1} Y _ {t}$. By Theorems 16.5.1 and 16.6 the calculations from the previous section show that

$$
    n(\widehat{\alpha}-1) \underset{d}{\rightarrow} \frac{\int _ {0}^{1} W^{\ast} d W}{\int _ {0}^{1} W^{\ast 2}} .
$$

This is similar to the distribution in Theorem 16.9. This is known as the Dickey-Fuller coefficient distribution for the case of an included intercept.

Similarly if we estimate an AR(1) model with an intercept and trend the estimated model is $Y _ {t}=$ $\mu+\beta t+\alpha Y _ {t-1}+e _ {t}$. By the Frisch-Waugh-Lovell Theorem this is equivalent to regression on the detrended series $Y _ {t}^{\ast \ast}$. Applying Theorems 16.5.2 and 16.6, we find

$$
    n(\widehat{\alpha}-1) \underset{d}{\rightarrow} \frac{\int _ {0}^{1} W^{\ast \ast} d W}{\int _ {0}^{1} W^{\ast \ast 2}} .
$$

This is known as the Dickey-Fuller coefficient distribution for the case of an included intercept and linear trend.

Similar results arise for the t-ratios. We summarize the results in the following theorem.

**Note (addendum).** Mathematical completion: Assume $\sigma^{2} = 𝔼[e _ {t}^{2}] \gt 0$ (and $n \ge 4$; initial $Y _ {0}$ cancels out of both $Y _ {t}^{\ast}$ and $Y _ {t}^{\ast\ast}$ identically). A crucial measurability point for Lean-4 formalization is that `Theorem 16.6` *cannot* be applied directly to $X _ {t} = Y _ {t}^{\ast}$ or $X _ {t} = Y _ {t}^{\ast\ast}$ because $\bar{Y} = \frac{1}{n-1}\sum _ {s=1}^{n-1}Y _ {s}$ and the OLS trend projection $\widehat{\gamma} _ {n} = \bigl(\sum _ {s=1}^{n-1}X _ {s}X _ {s}^{\prime}\bigr)^{-1}\sum _ {s=1}^{n-1}X _ {s}Y _ {s}$ ($X _ {s} = (1, s)^{\prime}$) depend on future values $Y _ {t+1}, \dots, Y _ {n-1} \notin ℱ _ {t}$, violating the adaptedness premise $X _ {t} \in ℱ _ {t}$ of `Theorem 16.6`! Instead, expand the finite-sample Frisch–Waugh–Lovell numerator (`Theorem 3.5`, over the $n - 1$ regression observations $s = 1, \dots, n - 1$, where $\frac{1}{n-1}\sum _ {s=1}^{n-1}Y _ {s} = \bar{Y} _ {n} + O _ {p}(n^{-1/2})$ so $n^{-1/2}(\frac{1}{n-1}\sum _ {s=1}^{n-1}Y _ {s} - \bar{Y} _ {n}) = O _ {p}(n^{-1}) = o _ {p}(1){}$): (1) *Intercept case*: $\frac{1}{n}\sum _ {t=1}^{n-1}Y _ {t}^{\ast}e _ {t+1} = \frac{1}{n}\sum _ {t=1}^{n-1}Y _ {t}e _ {t+1} - \bigl(n^{-1/2}\bar{Y}\bigr)\bigl(n^{-1/2}\sum _ {t=1}^{n-1}e _ {t+1}\bigr)$, where every summand in the first term has $Y _ {t} \in ℱ _ {t}$ and `Theorem 16.1` + the exact telescoping identity in `Theorem 16.9` yield *joint* convergence $\bigl(n^{-1}\sum _ {t=1}^{n-1}Y _ {t}e _ {t+1},\thinspace n^{-1/2}\bar{Y},\thinspace n^{-1/2}\sum _ {t=1}^{n-1}e _ {t+1},\thinspace n^{-2}\sum _ {t=1}^{n-1}Y _ {t}^{\ast2}\bigr) \xrightarrow{d} \bigl(\sigma^{2}\int _ {0}^{1}W\thinspace dW,\thinspace \sigma\int _ {0}^{1}W,\thinspace \sigma W(1),\thinspace \sigma^{2}\int _ {0}^{1}W^{\ast2}\bigr)$, giving $\frac{1}{n}\sum _ {t=1}^{n-1}Y _ {t}^{\ast}e _ {t+1} \xrightarrow{d} \sigma^{2}\bigl[\int _ {0}^{1}W\thinspace dW - (\int _ {0}^{1}W)W(1)\bigr] = \sigma^{2}\int _ {0}^{1}W^{\ast}\thinspace dW$ (with $\int _ {0}^{1}W^{\ast}\thinspace dW = \frac{1}{2}(W(1)^{2} - 1) - W(1)\int _ {0}^{1}W$) and $\int _ {0}^{1}W^{\ast2} \gt 0$ a.s. (since $W$ is non-constant a.s.). (2) *Intercept-and-trend case*: Because deterministic $X _ {t} = (1, t)^{\prime}$ is $ℱ _ {t}$-measurable, $\frac{1}{n}\sum _ {t=1}^{n-1}Y _ {t}^{\ast\ast}e _ {t+1}$ ${} = \frac{1}{n}\sum _ {t=1}^{n-1}Y _ {t}e _ {t+1} - \bigl(n^{-1/2}\widehat{\gamma} _ {n}^{\prime}D _ {n}\bigr)\bigl(n^{-1/2}D _ {n}^{-1}\sum _ {t=1}^{n-1}X _ {t}e _ {t+1}\bigr) \xrightarrow{d} \sigma^{2}\bigl[\int _ {0}^{1}W\thinspace dW - (\int _ {0}^{1}WX^{\prime})(\int _ {0}^{1}XX^{\prime})^{-1}(\int _ {0}^{1}X\thinspace dW)\bigr]$ ${} = \sigma^{2}\int _ {0}^{1}W^{\ast\ast}\thinspace dW$ jointly with $n^{-2}\sum _ {t=1}^{n-1}Y _ {t}^{\ast\ast2} \xrightarrow{d} \sigma^{2}\int _ {0}^{1}W^{\ast\ast2} \gt 0$ a.s. (since $W \notin \mathop{\mathrm{span}}\nolimits\lbrace1, r\rbrace$ a.s.), and $\widehat{\sigma}^{2} \xrightarrow{p} \sigma^{2}$ by FWL residual algebra (Dickey and Fuller (1979, Theorem 4.2)). Note also two crucial scope facts: if the true DGP is a random walk *with nonzero drift* $Y _ {t} = \mu _ {0} + Y _ {t-1} + e _ {t}$ ($\mu _ {0} \ne 0$), the intercept-plus-trend limits in `Theorem 16.11` remain completely invariant to $\mu _ {0}$ (since $Y _ {t} = Y _ {0} + \mu _ {0}t + S _ {t}$ and $(1, t)^{\prime}$ projects out $Y _ {0} + \mu _ {0}t$), whereas in the *intercept-only* regression $\mu _ {0}t$ is not projected out and dominates $S _ {t}$, making $n^{3/2}(\widehat{\alpha} - 1) \xrightarrow{d} \mathrm{N}(0, 12\sigma^{2}/\mu _ {0}^{2})$ and $T \xrightarrow{d} \mathrm{N}(0, 1)$ (West (1988, Theorem 1))! Finally, replacing OLS detrending by local-to-unity GLS quasi-differencing at $\bar{c} = -7$ (intercept) and $\bar{c} = -13.5$ (linear trend) yields the Elliott, Rothenberg, and Stock (1996, Theorem 2) DF-GLS test with substantially higher local asymptotic power.

**Note.** Derived in Section 16.10 immediately preceding the theorem box by applying the Frisch-Waugh-Lovell Theorem (Theorem 3.5), Theorem 16.5, and Theorem 16.6. Section 16.10 AR(1) Estimation with an Intercept. Source passage: Ch_16/Ch_16.md, lines 527-543; proof lines 499-511, 517-525; manuscript p. 564.

**Note (references).** (1) Dickey, David A. and Wayne A. Fuller (1979): “Distribution of the estimators for autoregressive time series with a unit root,” *Journal of the American Statistical Association*, 74, 427-431. · [DOI 10.1080/01621459.1979.10482531](https://doi.org/10.1080/01621459.1979.10482531) (2) Elliott, Graham, Thomas J. Rothenberg, and James H. Stock (1996): “Efficient tests for an autoregressive unit root,” *Econometrica*, 64, 813-836. · [DOI 10.2307/2171846](https://doi.org/10.2307/2171846) (3) West, Kenneth D. (1988): “Asymptotic normality, when regressors have a unit root,” *Econometrica*, 56, 1397-1417. · [DOI 10.2307/1913104](https://doi.org/10.2307/1913104)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch16/DickeyFullerAffineLimit.lean#L130-L322)

---

[Previous part](part_02.md) · [Next part](part_04.md)
