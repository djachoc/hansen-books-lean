[Econometrics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.11

**Depends on:** Definition (10.14 trimmed bootstrap variance), Theorem 10.2

**Regime.** Independent replications of the bounded trimmed statistic at fixed n, B tending to infinity.

**Delivers.** Consistency of the simulated trimmed variance for its conditional variance.

**Statement.**
**Theorem 10.11** As $B \rightarrow \infty, \widehat{𝑽} _ {\theta}^{\text {boot,B }, \tau} \underset{p^{\ast}}{\longrightarrow} \widehat{𝑽} _ {\theta}^{\text {boot, } \tau}=\mathop{\mathrm{var}}\nolimits\left[Z _ {n}^{\ast \ast}\right]$.

**Proof.**
We first examine the behavior of $\widehat{𝑽} _ {\theta}^{\text {boot,B }}$ as the number of bootstrap replications $B$ grows to infinity. It is a sample variance of independent bounded random vectors. Thus by the bootstrap WLLN (Theorem 10.2) $\widehat{𝑽} _ {\theta}^{\text {boot, } \mathrm{B}, \tau}$ converges in bootstrap probability to the variance of $Z _ {n}^{\ast \ast}$.

**Note (printed slip).** The paragraph that argues the theorem opens “We first examine the behavior of $\widehat{𝑽} _ {\theta}^{\text{boot,B}}$”, without $\tau$. The estimator meant is the trimmed one, $\widehat{𝑽} _ {\theta}^{\text{boot,B},\tau}$, as in the rest of the paragraph and in the theorem: only the trimmed draws are bounded.

**Note (addendum).** Mathematical completion (valid proof of `Theorem 10.11`): Read $\mathop{\mathrm{var}}\nolimits[Z _ n^{\ast\ast}]$ as the conditional variance $\widehat{𝑽} _ \theta^{\mathrm{boot},\tau} = \mathop{\mathrm{var}}\nolimits^\ast[Z _ n^{\ast\ast}]$ at fixed sample size $n \ge 1$ with $B \ge 2$ tending to $\infty$. Strictly speaking, `Theorem 10.2` sends $n \to \infty$ rather than $B \to \infty$; at fixed $n$ and for *every* sample realization $\omega \in \Omega$, the replications $Z _ n^{\ast\ast}(1), \dots, Z _ n^{\ast\ast}(B)$ are conditionally i.i.d. under $ℙ^\ast(\cdot \mid \omega)$ and uniformly bounded ($\Vert Z _ n^{\ast\ast}(b)\Vert \le \tau _ n \lt \infty$), so both $\lbrace Z _ n^{\ast\ast}(b)\rbrace _ {b=1}^B$ and $\lbrace Z _ n^{\ast\ast}(b)Z _ n^{\ast\ast}(b)'\rbrace _ {b=1}^B$ have finite conditional expectations and variances bounded by $\tau _ n^2$ and $\tau _ n^4$. Conditional Chebyshev's inequality (`Result (Chebyshev's Inequality B.38)`) directly gives $ℙ^\ast(\Vert\bar{Z} _ n^{\ast\ast} - 𝔼^\ast[Z _ n^{\ast\ast}]\Vert \gt \epsilon) \le \tau _ n^2 / (B\epsilon^2) \to 0$ and $ℙ^\ast(\Vert\frac{1}{B}\sum _ {b=1}^B Z _ n^{\ast\ast}(b)Z _ n^{\ast\ast}(b)' - 𝔼^\ast[Z _ n^{\ast\ast}Z _ n^{\ast\ast'\prime}]\Vert _ F \gt \epsilon) \le k \tau _ n^4 / (B\epsilon^2) \to 0$ uniformly over $\Omega$ as $B \to \infty$, whence continuous mapping yields $\widehat{𝑽} _ \theta^{\mathrm{boot},B,\tau} = \frac{B}{B-1}\negthinspace\left(\frac{1}{B}\sum _ {b=1}^B \mkern0mu Z _ n^{\ast\ast}(b)Z _ n^{\ast\ast}(b)' - \bar{Z} _ n^{\ast\ast}\mkern0mu \bar{Z} _ n^{\ast\ast\prime}\right) \xrightarrow{p^\ast} \mathop{\mathrm{var}}\nolimits^\ast[Z _ n^{\ast\ast}]$ at rate $O _ {p^\ast}(B^{-1/2})$.

**Note.** The argument is in the running text on working-copy line 722. Section 10.14 Trimmed Estimator of Bootstrap Variance. Source passage: Ch_10/Ch_10.md, lines 724-724; proof lines 722-722; manuscript p. 276.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/BootstrapCLTAndVariance.lean#L1821-L1862)
