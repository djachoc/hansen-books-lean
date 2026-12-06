[Econometrics: records](../README.md) / [`ch14`](README.md)

### Definition (14.11 normalized sample mean)

**Depends on:** none

**Statement.**
We are interested in an asymptotic approximation for the distribution of the normalized sample mean

$$
    S _ {n}=\frac{1}{\sqrt{n}} \sum _ {t=1}^{n} u _ {t} \qquad (14.12)
$$

where $u _ {t}$ is mean zero with variance $𝔼\left[u _ {t} u _ {t}^{\prime}\right]=\Sigma\lt\infty$. In this section we present a CLT for the case where $u _ {t}$ is a martingale difference sequence.

**Note (addendum).** Mathematical completion: For $u _ t \in ℝ^m$ with $𝔼[u _ t] = 0$ and $𝔼\Vert u _ t\Vert^2 \lt \infty$, the normalized partial sum $Z _ n = n^{-1/2}\sum _ {t=1}^n u _ t = \sqrt{n}\bar{u} _ n$ has exact finite-sample mean $𝔼[Z _ n] = 0$ and covariance matrix $\mathop{\mathrm{var}}\nolimits[Z _ n] = \frac{1}{n}\sum _ {t=1}^n \sum _ {s=1}^n 𝔼[u _ t u _ s']$; when $(u _ t, ℱ _ t)$ is an MDS (`Definition 14.4`), `Theorem 14.10`(2) annihilates all off-diagonal cross-terms $t \ne s$, simplifying $\mathop{\mathrm{var}}\nolimits[Z _ n] = \frac{1}{n}\sum _ {t=1}^n 𝔼[u _ t u _ t']$ (and $\mathop{\mathrm{var}}\nolimits[Z _ n] = \Sigma$ identically for all $n \ge 1$ if $𝔼[u _ t u _ t'] = \Sigma$ is constant across $t$).

**Note.** Section 14.11 CLT for Martingale Differences. Source passage: Ch_14/Ch_14.md, lines 412-418; manuscript p. 457.
