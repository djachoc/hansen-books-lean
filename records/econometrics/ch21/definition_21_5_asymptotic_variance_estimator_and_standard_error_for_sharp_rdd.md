[Econometrics: records](../README.md) / [`ch21`](README.md)

### Definition (21.5 asymptotic variance estimator and standard error for sharp RDD)

**Depends on:** Definition (21.4 local linear sharp RDD estimator)

**Statement.**
The asymptotic variance can be estimated by the sum of the asymptotic variance estimators of the two boundary regression estimators as described in Section 19.16. Let $\widetilde{e} _ {i}$ be the leave-one-out prediction error and set

$$
    \begin{aligned}
    & Z _ {i}=\binom{1}{X _ {i}-c} \cr
    & K _ {i}=K\left(\frac{X _ {i}-c}{h}\right) .
    \end{aligned}
$$

The covariance matrix estimators are

$$
    \begin{aligned}
    & \widehat{𝑽} _ {0}=\left(\sum _ {i=1}^{n} K _ {i} Z _ {i} Z _ {i}^{\prime} \mathbb{1}\left\lbrace X _ {i}\lt c\right\rbrace\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu K _ {i}^{2} Z _ {i} Z _ {i}^{\prime} \mkern0mu \widetilde{e} _ {i}^{2} \mathbb{1}\left\lbrace X _ {i}\lt c\right\rbrace\right)\left(\sum _ {i=1}^{n} K _ {i} Z _ {i} Z _ {i}^{\prime} \mathbb{1}\left\lbrace X _ {i}\lt c\right\rbrace\right)^{-1} \cr
    & \widehat{𝑽} _ {1}=\left(\sum _ {i=1}^{n} K _ {i} Z _ {i} Z _ {i}^{\prime} \mathbb{1}\left\lbrace X _ {i} \geq c\right\rbrace\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu K _ {i}^{2} Z _ {i} Z _ {i}^{\prime} \mkern0mu \widetilde{e} _ {i}^{2} \mathbb{1}\left\lbrace X _ {i} \geq c\right\rbrace\right)\left(\sum _ {i=1}^{n} K _ {i} Z _ {i} Z _ {i}^{\prime} \mathbb{1}\left\lbrace X _ {i} \geq c\right\rbrace\right)^{-1} .
    \end{aligned}
$$

The asymptotic variance estimator for $\widehat{\theta}$ is the sum of the first diagonal element from these two covariance matrix estimators, $\left[\widehat{𝑽} _ {0}\right] _ {11}+\left[\widehat{𝑽} _ {0}\right] _ {11}$. The standard error for $\widehat{\theta}$ is the square root of the variance estimator.

**Note (printed slip).** The formula for the asymptotic variance estimator prints $\left[\widehat{𝑽} _ {0}\right] _ {11}+\left[\widehat{𝑽} _ {0}\right] _ {11}$; read $\left[\widehat{𝑽} _ {0}\right] _ {11}+\left[\widehat{𝑽} _ {1}\right] _ {11}$, summing the first diagonal elements of $\widehat{𝑽} _ {0}$ and $\widehat{𝑽} _ {1}$.

**Note (addendum).** Mathematical completion: Because $m(x)$ has a jump discontinuity at $x = c$, the leave-one-out prediction error $\widetilde{e} _ {i} = Y _ {i} - \widetilde{m} _ {-i}(X _ {i})$ must be computed strictly within observation $i$'s own treatment regime—fitting $\widetilde{m} _ {-i}(X _ {i})$ using only $\lbrace j \ne i : X _ {j} \lt c\rbrace$ when $X _ {i} \lt c$ and only $\lbrace j \ne i : X _ {j} \ge c\rbrace$ when $X _ {i} \ge c$—otherwise smoothing across $c$ contaminates $\widetilde{e} _ {i}^{2}$ by $O(\bar{\theta}^{2}) = O(1)$ near the cut-off. Well-posedness requires invertible one-sided Gram matrices at $c$ and at least two neighboring same-side observations $j \ne i$ within bandwidth $h$ of each $X _ {i}$ having $K _ {i} \gt 0$ (in sparse local windows, in-sample one-sided LL residuals $Y _ {i} - \widehat{\beta} _ {d}(c)^{\prime}Z _ {i}$ or nearest-neighbor residuals avoid singular leave-one-out fits; Calonico, Cattaneo, and Titiunik (2014, Section 2.4)). Whenever defined, $\widehat{𝑽} _ {0} \ge 0$ and $\widehat{𝑽} _ {1} \ge 0$ are symmetric positive semidefinite sums of outer products, $\lbrace X _ {i} \lt c\rbrace \cap \lbrace X _ {i} \ge c\rbrace = \emptyset$ makes $\mathop{\mathrm{cov}}\nolimits(\widehat{\beta} _ {0}(c), \widehat{\beta} _ {1}(c) \mid 𝑿) = 0$ under independent sampling, and under the hypotheses of `Result (21.5 asymptotic bias and variance of sharp RDD estimator)` with $\sup _ {0 \lt \vert x - c\vert \lt \delta _ {0}}𝔼[e _ {i}^{4} \mid X _ {i} = x] \lt \infty$, $nh([\widehat{𝑽} _ {0}] _ {11} + [\widehat{𝑽} _ {1}] _ {11}) \xrightarrow{p} R _ {K}^{\ast}\bigl(\frac{\sigma^{2}(c-)}{f(c-)} + \frac{\sigma^{2}(c+)}{f(c+)}\bigr)$.

**Note.** Section 21.5 Inference. Source passage: Ch_21/Ch_21.md, lines 120-138; manuscript p. 750-751.

**Note (references).** (1) Calonico, Sebastian, Matias D. Cattaneo, and Rocío Titiunik (2014): “Robust nonparametric confidence intervals for regression-discontinuity designs,” *Econometrica*, 82, 2295-2326. · [DOI 10.3982/ecta11757](https://doi.org/10.3982/ecta11757)
