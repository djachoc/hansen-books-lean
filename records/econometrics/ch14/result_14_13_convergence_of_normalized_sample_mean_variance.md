[Econometrics: records](../README.md) / [`ch14`](README.md)

### Result (14.13 convergence of normalized sample mean variance)

**Depends on:** Definition 14.1, Definition 14.2, Definition (14.11 normalized sample mean), Definition (14.12 strong mixing and beta-mixing), Result (14.8 variance of sample mean under stationarity), Theorem 14.13, hansen_2022_probabilitystatistics :: Theorem A.4, Result (Triangle Inequality B.16)

**Regime.** strictly stationary mean-zero vector u_t with mixing coefficients alpha(ell), E&#124;&#124;u_t&#124;&#124;^r < infty for some r > 2, and sum\_{ell=0}^infty alpha(ell)^{1-2/r} < infty

**Delivers.** exact Bartlett-weighted variance formula (14.15), absolute summability of autocovariances, and convergence var[S_n] -> Omega = sum\_{ell=-infty}^infty Gamma(ell)

**Statement.**
In the vector case define the variance $\Sigma=𝔼\left[u _ {t} u _ {t}^{\prime}\right]$ and the matrix covariance $\Gamma(\ell)=𝔼\left[u _ {t} u _ {t-\ell}^{\prime}\right]$ which satisfies $\Gamma(-\ell)=\Gamma(\ell)^{\prime}$. We obtain by a calculation analogous to (14.14)

$$
    \mathop{\mathrm{var}}\nolimits\left[S _ {n}\right]=\Sigma+\sum _ {\ell=1}^{n}\left(1-\frac{\ell}{n}\right)\left(\Gamma(\ell)+\Gamma(\ell)^{\prime}\right)=\sum _ {\ell=-n}^{n}\left(1-\frac{\vert\ell\vert}{n}\right) \Gamma(\ell) . \qquad (14.15)
$$

This implies that (14.15) converges if $𝔼\left\Vert u _ {t}\right\Vert^{r}\lt\infty$ and $\sum _ {\ell=0}^{\infty} \alpha(\ell)^{1-2 / r}\lt\infty$. We conclude that under these assumptions

$$
    \mathop{\mathrm{var}}\nolimits\left[S _ {n}\right] \rightarrow \sum _ {\ell=-\infty}^{\infty} \Gamma(\ell) \stackrel{\text { def }}{=} \Omega . \qquad (14.17)
$$

**Referenced equations:**

$$
    \begin{aligned}
    \mathop{\mathrm{var}}\nolimits[\bar{Y}] & =\frac{1}{n^{2}}\left(n \sigma^{2}+2(n-1) \gamma(1)+2(n-2) \gamma(2)+\cdots+2 \gamma(n-1)\right) \cr
    & =\frac{\sigma^{2}}{n}+\frac{2}{n} \sum _ {\ell=1}^{n}\left(1-\frac{\ell}{n}\right) \gamma(\ell) . \qquad (14.8)
    \end{aligned}
$$

$$
    S _ {n}=\frac{1}{\sqrt{n}} \sum _ {t=1}^{n} u _ {t} \qquad (14.12)
$$

$$
    \Vert 𝑨+𝑩\Vert \leq\Vert 𝑨\Vert+\Vert 𝑩\Vert . \qquad (\text{B.16})
$$

**Proof.**
In (14.8) we found that in the scalar case

$$
    \mathop{\mathrm{var}}\nolimits\left[S _ {n}\right]=\sigma^{2}+2 \sum _ {\ell=1}^{n}\left(1-\frac{\ell}{n}\right) \gamma(\ell)
$$

where $\sigma^{2}=\mathop{\mathrm{var}}\nolimits\left[u _ {t}\right]$ and $\gamma(\ell)=\mathop{\mathrm{cov}}\nolimits\left(u _ {t}, u _ {t-\ell}\right)$. Since $\gamma(-\ell)=\gamma(\ell)$ this can be written as

$$
    \mathop{\mathrm{var}}\nolimits\left[S _ {n}\right]=\sum _ {\ell=-n}^{n}\left(1-\frac{\vert\ell\vert}{n}\right) \gamma(\ell) . \qquad (14.14)
$$

A necessary condition for $S _ {n}$ to converge to a normal distribution is that the variance (14.15) converges to a limit. Indeed, as $n \rightarrow \infty$

$$
    \sum _ {\ell=1}^{n}\left(1-\frac{\ell}{n}\right) \Gamma(\ell)=\frac{1}{n} \sum _ {\ell=1}^{n-1} \sum _ {j=1}^{\ell} \Gamma(j) \rightarrow \sum _ {\ell=0}^{\infty} \Gamma(\ell) \qquad (14.16)
$$

where the convergence holds by the Theorem of Cesàro Means if the limit in (14.16) is convergent. A necessary condition for this to hold is that the covariances $\Gamma(\ell)$ decline to zero as $\ell \rightarrow \infty$. A sufficient condition is that the covariances are absolutely summable which can be verified using a mixing inequality. Using the triangle inequality (B.16) and Theorem 14.13.2, for any $r\gt2$

$$
    \sum _ {\ell=0}^{\infty}\Vert\Gamma(\ell)\Vert \leq 8\left(𝔼\left\Vert u _ {t}\right\Vert^{r}\right)^{2 / r} \sum _ {\ell=0}^{\infty} \alpha(\ell)^{1-2 / r} .
$$

**Note (printed slip).** In equation (14.16) of the derivation, the right-hand limit prints lower summation index $\ell=0$ in $\sum _ {\ell=0}^{\infty} \Gamma(\ell)$, whereas the left-hand sum starts at $\ell=1$ (with $\Gamma(0)=\Sigma$ separated out in (14.15)); read $\sum _ {\ell=1}^{\infty} \Gamma(\ell)$.

**Note (addendum).** Mathematical completion: Assume $(Y _ t) _ {t \in ℤ}$ is covariance stationary in $ℝ^m$ (`Definition 14.1`, $𝔼\Vert Y _ t\Vert^2 \lt \infty$) with autocovariance matrices $\Gamma(\ell) = 𝔼[(Y _ t - \mu)(Y _ {t-\ell} - \mu)'] \in ℝ^{m \times m}$ satisfying entrywise (equivalently operator/Frobenius-norm) absolute summability $\sum _ {\ell=-\infty}^\infty \Vert\Gamma(\ell)\Vert _ F \lt \infty$. First, verify the double-sum grouping in (14.16) for $Z _ n = n^{-1/2}\sum _ {t=1}^n (Y _ t - \mu)$: expanding $\mathop{\mathrm{var}}\nolimits[Z _ n] = \frac{1}{n}\sum _ {t=1}^n \sum _ {s=1}^n 𝔼[(Y _ t - \mu)(Y _ s - \mu)'] = \frac{1}{n}\sum _ {t=1}^n \sum _ {s=1}^n \Gamma(t - s)$ and changing variables to $\ell = t - s \in \lbrace-(n - 1), \dots, n - 1\rbrace$, for each fixed $\ell$ there are exactly $n - \vert\ell\vert$ pairs $(t, s) \in \lbrace1, \dots, n\rbrace^2$ with $t - s = \ell$ (namely $s \in \lbrace\max(1, 1 - \ell), \dots, \min(n, n - \ell)\rbrace$), yielding the exact Bartlett-weighted $\text{finite-}n$ identity $\mathop{\mathrm{var}}\nolimits[Z _ n] = \sum _ {\ell=-(n-1)}^{n-1} \big(1 - \frac{\vert\ell\vert}{n}\big)\Gamma(\ell)$. Define $f _ n(\ell) := \big(1 - \frac{\vert\ell\vert}{n}\big)\mathbb{1} _ {\lbrace\vert\ell\vert \lt n\rbrace}\Gamma(\ell)$ for $\ell \in ℤ$; then $\lim _ {n \to \infty} f _ n(\ell) = \Gamma(\ell)$ for each fixed $\ell \in ℤ$ and $\Vert f _ n(\ell)\Vert _ F \le \Vert\Gamma(\ell)\Vert _ F$ for all $n \ge 1$ and $\ell \in ℤ$. Since $\sum _ {\ell \in ℤ} \Vert\Gamma(\ell)\Vert _ F \lt \infty$, the Dominated Convergence Theorem applied to counting measure on $ℤ$ proves $\lim _ {n \to \infty} \mathop{\mathrm{var}}\nolimits[Z _ n] = \sum _ {\ell=-\infty}^\infty \Gamma(\ell) = \Omega$.

**Note.** Derived directly in Section 14.13 prior to Theorem 14.15. Section 14.13 CLT for Correlated Observations. Source passage: Ch_14/Ch_14.md, lines 516-520, 534-538; proof lines 504-514, 522-532; manuscript p. 459-460.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/StationarySums.lean#L242-L281)
