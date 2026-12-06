[Econometrics: records](../README.md) / [`ch10`](README.md)

### Result (10.3 smooth functions of sample means)

**Depends on:** Definition (10.3 jackknife variance estimator), Result (10.3 jackknife variance of the mean)

**Regime.** Random sample, smooth function of a sample mean and first-order expansion.

**Delivers.** Approximate equality of the jackknife and delta-method variance estimators.

**Statement.**
Thus $\widehat{𝑽} _ {\widehat{\theta}}^{\text {jack }}$ is approximately the delta-method estimator. Once again, we see that the jackknife estimator automatically calculates what is effectively the delta-method variance estimator, but without requiring the user to explicitly calculate the derivative of $g(x)$.

**Referenced equations:**

$$
    \widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{jack}}=\frac{n-1}{n} \sum _ {i=1}^{n}\left(\widehat{\theta} _ {(-i)}-\bar{\theta}\right)\left(\widehat{\theta} _ {(-i)}-\bar{\theta}\right)^{\prime} \qquad (10.1)
$$

$$
    \bar{Y} _ {(-i)}=\frac{1}{n-1} \sum _ {j \neq i} Y _ {j}=\frac{n}{n-1} \bar{Y}-\frac{1}{n-1} Y _ {i} . \qquad (10.2)
$$

$$
    \begin{aligned}
    \widehat{𝑽} _ {\bar{Y}}^{\text {jack }} & =\frac{n-1}{n} \sum _ {i=1}^{n}\left(\frac{1}{n-1}\right)^{2}\left(\bar{Y}-Y _ {i}\right)\left(\bar{Y}-Y _ {i}\right)^{\prime} \cr
    & =\frac{1}{n}\left(\frac{1}{n-1}\right) \sum _ {i=1}^{n}\left(\bar{Y}-Y _ {i}\right)\left(\bar{Y}-Y _ {i}\right)^{\prime}. \qquad (10.3)
    \end{aligned}
$$

**Proof.**
This argument extends directly to any "smooth function" estimator. Most of the estimators discussed so far in this textbook take the form $\widehat{\theta}=g(\bar{W})$ where $\bar{W}=n^{-1} \sum _ {i=1}^{n} W _ {i}$ and $W _ {i}$ is some vector-valued function of the data. For any such estimator $\widehat{\theta}$ the leave-one-out estimator equals $\widehat{\theta} _ {(-i)}=g\left(\bar{W} _ {(-i)}\right)$ and its jackknife estimator of variance is (10.1). Using (10.2) and a mean-value expansion we have the large-sample approximation

$$
    \begin{aligned}
    \widehat{\theta} _ {(-i)} & =g\left(\bar{W} _ {(-i)}\right) \cr
    & =g\left(\frac{n}{n-1} \bar{W}-\frac{1}{n-1} W _ {i}\right) \cr
    & \simeq g(\bar{W})-\frac{1}{n-1} 𝑮(\bar{W})^{\prime} W _ {i}
    \end{aligned}
$$

where $𝑮(x)=(\partial / \partial x) g(x)^{\prime}$. Thus

$$
    \widehat{\theta} _ {(-i)}-\bar{\theta} \simeq-\frac{1}{n-1} 𝑮(\bar{W})^{\prime}\left(W _ {i}-\bar{W}\right)
$$

and the jackknife estimator of the variance of $\widehat{\theta}$ approximately equals

$$
    \begin{aligned}
    \widehat{𝑽} _ {\widehat{\theta}}^{\text {jack }} & =\frac{n-1}{n} \sum _ {i=1}^{n}\left(\widehat{\theta} _ {(-i)}-\widehat{\theta} _ {(\cdot)}\right)\left(\widehat{\theta} _ {(-i)}-\widehat{\theta} _ {(\cdot)}\right)^{\prime} \cr
    & \simeq \frac{n-1}{n} 𝑮(\bar{W})^{\prime}\left(\frac{1}{(n-1)^{2}} \sum _ {i=1}^{n}\left(W _ {i}-\bar{W}\right)\left(W _ {i}-\bar{W}\right)^{\prime}\right) 𝑮(\bar{W}) \cr
    & =𝑮(\bar{W})^{\prime} \widehat{𝑽} _ {\bar{W}}^{\text {jack }} 𝑮(\bar{W})
    \end{aligned}
$$

where $\widehat{𝑽} _ {\bar{W}}^{\text {jack }}$ as defined in (10.3) is the conventional (and jackknife) estimator for the variance of $\bar{W}$.

**Note (printed slip).** The third line of the mean-value expansion of $\widehat{\theta} _ {(-i)}$ prints $g(\bar{W})-\frac{1}{n-1} 𝑮(\bar{W})^{\prime} W _ {i}$. Since $\frac{n}{n-1} \bar{W}-\frac{1}{n-1} W _ {i}=\bar{W}-\frac{1}{n-1}\left(W _ {i}-\bar{W}\right)$, the expansion is $g(\bar{W})-\frac{1}{n-1} 𝑮(\bar{W})^{\prime}\left(W _ {i}-\bar{W}\right)$. The omitted term is the same for every $i$, so the next display, for $\widehat{\theta} _ {(-i)}-\bar{\theta}$, is correct as printed.

**Note (addendum).** Mathematical completion (valid proof of `Result (10.3 smooth functions of sample means)`): Let $W _ 1, \dots, W _ n \in ℝ^m$ be i.i.d. with $𝔼[\Vert W _ i\Vert^2] \lt \infty$, $\mu = 𝔼[W _ i]$, and $\Sigma = \mathop{\mathrm{var}}\nolimits(W _ i)$, and let $g : U \to ℝ^q$ be continuously differentiable ($C^1$) on an open neighborhood $U \subset ℝ^m$ of $\mu$ with Jacobian $𝑮(w) = \frac{\partial}{\partial w} g(w)' \in ℝ^{m \times q}$ (extending $g(\bar{W} _ {(-i)})$ measurably on the vanishing-probability event $\lbrace\bar{W} _ {(-i)} \notin U\rbrace$). Since $\bar{W} _ {(-i)} - \bar{W} = -\frac{1}{n-1}(W _ i - \bar{W})$, `Theorem 6.15` applied to the integrable sequence $\Vert W _ i - \mu\Vert^2$ gives $\max _ {1 \le i \le n} \Vert\bar{W} _ {(-i)} - \bar{W}\Vert \le \frac{1}{n-1}(\max _ {1 \le i \le n}\Vert W _ i - \mu\Vert + \Vert\bar{W} - \mu\Vert) = o _ p(n^{-1/2}) + O _ p(n^{-1}) = o _ p(n^{-1/2})$, while $\bar{W} \xrightarrow{p} \mu$ by `Theorem 6.1`; hence $ℙ(\lbrace\bar{W}\rbrace \cup \lbrace\bar{W} _ {(-i)} : 1 \le i \le n\rbrace \subset B(\mu, \delta)) \to 1$ for any closed ball $B(\mu, \delta) \subset U$. On this event, componentwise Mean Value Theorem expansion yields $\widehat{\theta} _ {(-i)} - \widehat{\theta} = -\frac{1}{n-1}𝑮(\bar{W})'(W _ i - \bar{W}) + r _ i$ where $\Vert r _ i\Vert \le \frac{\omega _ n}{n-1}\Vert W _ i - \bar{W}\Vert$ and $\omega _ n = \max _ {1 \le i \le n} \sup _ {\zeta \in [\bar{W}, \bar{W} _ {(-i)}]} \Vert 𝑮(\zeta) - 𝑮(\bar{W})\Vert \xrightarrow{p} 0$ by continuity of $𝑮$ at $\mu$. Because $\sum _ {i=1}^n (W _ i - \bar{W}) = 0$, the linear part averages to zero, so $\widehat{\theta} _ {(-i)} - \bar{\theta} = -\frac{1}{n-1}𝑮(\bar{W})'(W _ i - \bar{W}) + (r _ i - \bar{r})$ with $n\frac{n-1}{n}\sum _ {i=1}^n \Vert r _ i - \bar{r}\Vert^2 \le \frac{\omega _ n^2}{n-1}\sum _ {i=1}^n \Vert W _ i - \bar{W}\Vert^2 = o _ p(1) O _ p(1) = o _ p(1)$; Cauchy–Schwarz then yields $n\widehat{𝑽} _ {\widehat{\theta}}^{\mathrm{jack}} = 𝑮(\bar{W})'\negthinspace\left(\frac{1}{n-1}\sum _ {i=1}^n (W _ i - \bar{W})(W _ i - \bar{W})'\right)\negthinspace 𝑮(\bar{W}) + o _ p(1) \xrightarrow{p} 𝑮(\mu)'\Sigma 𝑮(\mu)$ by `Theorem 6.1` and `Theorem 6.6` (Shao and Wu (1989, Theorem 1)). Notice that $C^1$ regularity of $g$ at $\mu$ is indispensable: if $g(w) = \vert w\vert$ at $\mu = 0$ with $\mathop{\mathrm{var}}\nolimits(W _ i) = \sigma^2 \gt 0$, then with probability approaching one every $\bar{W} _ {(-i)}$ has the sign of $\bar{W}$ (because $\max _ {1 \le i \le n}\vert\bar{W} _ {(-i)} - \bar{W}\vert = o _ p(n^{-1/2})$ while $\sqrt{n}\thinspace\bar{W} \xrightarrow{d} \mathrm{N}(0, \sigma^2){}$), so on that event $n\widehat{V}^{\mathrm{jack}} = \frac{1}{n-1}\sum _ {i=1}^n (W _ i - \bar{W})^2 \xrightarrow{p} \sigma^2$, whereas $\sqrt{n}\thinspace\vert\bar{W}\vert \xrightarrow{d} \vert\mathrm{N}(0, \sigma^2)\vert$ has variance $\sigma^2(1 - 2/\pi)$: the jackknife converges to the wrong constant.

**Note.** The argument is in the running text on working-copy lines 150–176. Section 10.3 Jackknife Estimation of Variance. Source passage: Ch_10/Ch_10.md, lines 177-177; proof lines 150-176; manuscript p. 261.

**Note (references).** (1) Shao, Jun and C. F. J. Wu (1989): “A general theory for jackknife variance estimation,” *The Annals of Statistics*, 17, 1176-1197. · [DOI 10.1214/aos/1176347263](https://doi.org/10.1214/aos/1176347263)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch10/JackknifeAndBootstrapCore.lean#L1475-L1765)
