[Econometrics: records](../README.md) / [`ch14`](../ch14.md) / part 7 of 9

### Result (14.29 non-identification of MA and ARMA models)

**Depends on:** Definition (14.20 MA(1) and MA(q) processes), Result (14.20 moments of MA(1) and MA(q) processes), Definition (14.22 invertible lag polynomial), Definition (14.27 ARMA and ARIMA processes), Definition (14.29 identification from autocorrelation function)

**Regime.** stationary MA(q) and ARMA(p,q) processes without root invertibility or common-factor restrictions

**Delivers.** non-identification of MA(q) parameters under root inversion (resolved by restricting to invertible roots) and non-identification of ARMA(p,q) parameters under cancelling AR and MA roots

**Statement.**
It turns out that the answer is that MA and ARMA models are generally not identified. Identification is achieved by restricting the class of polynomial operators. In contrast, AR models are generally identified.

**Proof.**
Let us start with the MA(1) model

$$
    Y _ {t}=e _ {t}+\theta e _ {t-1} .
$$

It has first-order autocorrelation

$$
    \rho(1)=\frac{\theta}{1+\theta^{2}} .
$$

Set $\omega=1 / \theta$. Then

$$
    \frac{\omega}{1+\omega^{2}}=\frac{1 / \omega}{1+(1 / \omega)^{2}}=\frac{\theta}{1+\theta^{2}}=\rho(1) .
$$

Thus the MA(1) model with coefficient $\omega=1 / \theta$ produces the same autocorrelations as the MA(1) model with coefficient $\theta$. For example, $\theta=1 / 2$ and $\omega=2$ each yield $\rho(1)=2 / 5$. There is no empirical way to distinguish between the models $Y _ {t}=e _ {t}+\theta e _ {t-1}$ and $Y _ {t}=e _ {t}+\omega e _ {t-1}$. Thus the coefficient $\theta$ is not identified.

The standard solution is to select the parameter which produces an invertible moving average polynomial. Since there is only one such choice this yields a unique solution. This may be sensible when there is reason to believe that shocks have their primary impact in the contemporaneous period and secondary (lesser) impact in the second period.

Now consider the MA(2) model

$$
    Y _ {t}=e _ {t}+\theta _ {1} e _ {t-1}+\theta _ {2} e _ {t-2} .
$$

The moving average polynomial can be factored as

$$
    \theta(z)=\left(1-\beta _ {1} z\right)\left(1-\beta _ {2} z\right)
$$

so that $\beta _ {1} \beta _ {2}=\theta _ {2}$ and $\beta _ {1}+\beta _ {2}=-\theta _ {1}$. The process has first- and second-order autocorrelations

$$
    \begin{aligned}
    & \rho(1)=\frac{\theta _ {1}+\theta _ {1} \theta _ {2}}{1+\theta _ {1}^{2}+\theta _ {2}^{2}}=\frac{-\beta _ {1}-\beta _ {2}-\beta _ {1}^{2} \beta _ {2}-\beta _ {1} \beta _ {2}^{2}}{1+\beta _ {1}^{2}+\beta _ {2}^{2}+2 \beta _ {1} \beta _ {2}+\beta _ {1}^{2} \beta _ {2}^{2}} \cr
    & \rho(2)=\frac{\theta _ {2}}{1+\theta _ {1}^{2}+\theta _ {2}^{2}}=\frac{\beta _ {1} \beta _ {2}}{1+\beta _ {1}^{2}+\beta _ {2}^{2}+2 \beta _ {1} \beta _ {2}+\beta _ {1}^{2} \beta _ {2}^{2}} .
    \end{aligned}
$$

If we replace $\beta _ {1}$ with $\omega _ {1}=1 / \beta _ {1}$ we obtain

$$
    \begin{aligned}
    & \rho(1)=\frac{-1 / \beta _ {1}-\beta _ {2}-\beta _ {2} / \beta _ {1}^{2}-\beta _ {2}^{2} / \beta _ {1}}{1+1 / \beta _ {1}^{2}+\beta _ {2}^{2}+2 \beta _ {2} / \beta _ {1}+\beta _ {2}^{2} / \beta _ {1}^{2}}=\frac{-\beta _ {1}-\beta _ {2} \beta _ {1}^{2}-\beta _ {2}-\beta _ {2}^{2} \beta _ {1}}{\beta _ {1}^{2}+1+\beta _ {2}^{2} \beta _ {1}^{2}+2 \beta _ {2} \beta _ {1}+\beta _ {2}^{2}} \cr
    & \rho(2)=\frac{\beta _ {2} / \beta _ {1}}{1+1 / \beta _ {1}^{2}+\beta _ {2}^{2}+2 \beta _ {2} / \beta _ {1}+\beta _ {2}^{2} / \beta _ {1}^{2}}=\frac{\beta _ {1} \beta _ {2}}{\beta _ {1}^{2}+1+\beta _ {1}^{2} \beta _ {2}^{2}+2 \beta _ {1} \beta _ {2}+\beta _ {2}^{2}}
    \end{aligned}
$$

which is unchanged. Similarly if we replace $\beta _ {2}$ with $\omega _ {2}=1 / \beta _ {2}$ we obtain unchanged first- and second-order autocorrelations. It follows that in the MA(2) model the factors $\beta _ {1}$ and $\beta _ {2}$ nor the coefficients $\theta _ {1}$ and $\theta _ {2}$ are identified. Consequently there are four distinct MA(2) models which are identifiably indistinguishable.

This analysis extends to the MA(q) model. The factors of the MA polynomial can be replaced by their inverses and consequently the coefficients are not identified.

The standard solution is to confine attention to MA(q) models with invertible roots. This technically solves the identification dilemma. This solution corresponds to the Wold decomposition, as it is defined in terms of the projection errors which correspond to the invertible representation.

A deeper identification failure occurs in ARMA models. Consider an ARMA(1,1) model

$$
    Y _ {t}=\alpha Y _ {t-1}+e _ {t}+\theta e _ {t-1} .
$$

Written in lag operator notation

$$
    (1-\alpha \mathrm{L}) Y _ {t}=(1+\theta \mathrm{L}) e _ {t} .
$$

The identification failure is that when $\alpha=-\theta$ then the model simplifies to $Y _ {t}=e _ {t}$. This means that the continuum of models with $\alpha=-\theta$ are all identical and the coefficients are not identified.

This extends to higher order ARMA models. Take the ARMA(2,2) model written in factored lag operator notation

$$
    \left(1-\alpha _ {1} \mathrm{\nobreakspace L}\right)\left(1-\alpha _ {2} \mathrm{\nobreakspace L}\right) Y _ {t}=\left(1+\theta _ {1} \mathrm{\nobreakspace L}\right)\left(1+\theta _ {2} \mathrm{\nobreakspace L}\right) e _ {t} .
$$

The models with $\alpha _ {1}=-\theta _ {1}, \alpha _ {1}=-\theta _ {2}, \alpha _ {2}=-\theta _ {1}$, or $\alpha _ {2}=-\theta _ {2}$ all simplify to an ARMA(1,1). Thus all these models are identical and hence the coefficients are not identified.

The problem is called "cancelling roots" due to the fact that it arises when there are two identical lag polynomial factors in the AR and MA polynomials.

**Note (addendum).** Mathematical completion: Supply the exact algebra and edge cases for all three non-identification mechanisms (Brockwell and Davis (1991, Section 3.5), Ansley, Spivey, and Wrobleski (1977)): (1) *Non-invertible* $\mathop{\mathrm{MA}}\nolimits(1)$ *variance rescaling*: In (14.46), $Y _ t = e _ t + \theta _ 1 e _ {t-1}$ ($e _ t \sim \mathrm{WN}(0, \sigma^2){}$) vs $\widetilde{Y} _ t = \widetilde{e} _ t + \theta _ 1^{-1}\widetilde{e} _ {t-1}$ ($\widetilde{e} _ t \sim \mathrm{WN}(0, \widetilde{\sigma}^2){}$) for $\vert\theta _ 1\vert \gt 1$ share identical autocorrelations $\rho(1) = \frac{\theta _ 1}{1 + \theta _ 1^2} = \frac{\theta _ 1^{-1}}{1 + \theta _ 1^{-2}}$ for any $\sigma^2, \widetilde{\sigma}^2 \gt 0$, AND share the exact same autocovariance function $(\gamma(0), \gamma(1)) = (\sigma^2(1 + \theta _ 1^2), \sigma^2\theta _ 1)$ (hence identical Gaussian likelihood!) upon rescaling the innovation variance to $\widetilde{\sigma}^2 := \sigma^2 \theta _ 1^2$! Indeed, define $\widetilde{e} _ t := (1 + \theta _ 1^{-1}\mathrm{L})^{-1}(1 + \theta _ 1 \mathrm{L})e _ t = e _ t + (\theta _ 1 - \theta _ 1^{-1})\sum _ {j=1}^\infty (-\theta _ 1^{-1})^{j-1}e _ {t-j}$ in $L^2$: its spectral density is $\frac{\sigma^2}{2\pi}\big\vert\frac{1 + \theta _ 1 e^{-i\lambda}}{1 + \theta _ 1^{-1}e^{-i\lambda}}\big\vert^2 = \frac{\sigma^2 \theta _ 1^2}{2\pi}$, so $\widetilde{e} _ t \sim \mathrm{WN}(0, \sigma^2\theta _ 1^2)$ is the true Wold innovation of $Y _ t$, whereas $e _ t$ is NOT in $ℳ _ t^Y$ because $(1 + \theta _ 1 \mathrm{L})^{-1}$ diverges on $\vert z\vert \le 1$! At the unit-root boundary $\vert\theta _ 1\vert = 1$, the two models coalesce ($\theta _ 1 = \theta _ 1^{-1} = \pm 1$), giving a unique $\theta _ 1$ for $\vert\rho(1)\vert = 1/2$, although $1 \pm z$ vanishes on $\vert z\vert = 1$ so $Y _ t$ is not invertible into an $\mathop{\mathrm{AR}}\nolimits(\infty)$ with $\ell^1$ weights (`Theorem 14.19`). (2) *Real-root vs complex-conjugate root count in* $\mathop{\mathrm{MA}}\nolimits(q)$: In $\mathop{\mathrm{MA}}\nolimits(2)$, $\theta(z) = (1 - \lambda _ 1 z)(1 - \lambda _ 2 z)$ has *real* coefficients $(\theta _ 1, \theta _ 2) \in ℝ^2$ iff either $\lambda _ 1, \lambda _ 2 \in ℝ$ (where flipping $\lambda _ 1 \leftrightarrow \lambda _ 1^{-1}$ and $\lambda _ 2 \leftrightarrow \lambda _ 2^{-1}$ independently yields up to $2^2 = 4$ real $\mathop{\mathrm{MA}}\nolimits(2)$ models when $\vert\lambda _ 1\vert \ne \vert\lambda _ 2\vert$ and $\vert\lambda _ i\vert \notin \lbrace0, 1\rbrace$) OR $\lambda _ 2 = \bar{\lambda} _ 1 \in ℂ \setminus ℝ$ are non-real complex conjugates ($\vert\lambda _ 1\vert \ne 1$), in which case flipping ONLY ONE root breaks conjugate symmetry and produces complex coefficients—both roots must be flipped simultaneously to $(\lambda _ 1^{-1}, \bar{\lambda} _ 1^{-1})$, yielding ${2}$ (not ${4}$) real observationally equivalent $\mathop{\mathrm{MA}}\nolimits(2)$ models! Imposing invertibility ($\vert z _ j\vert \ge 1$, or strict $\vert z _ j\vert \gt 1$) selects a unique canonical root configuration. (3) *Common-root cancellation in* $\mathop{\mathrm{ARMA}}\nolimits(p, q)$: Whenever $\alpha(z)$ and $\theta(z)$ share a common factor $(1 - c z)$ ($\vert c\vert \lt 1$), causal $\mathop{\mathrm{ARMA}}\nolimits$ models $(1 - c\mathrm{L})\alpha(\mathrm{L})Y _ t = (1 - c\mathrm{L})\theta(\mathrm{L})e _ t$ and $\alpha(\mathrm{L})Y _ t = \theta(\mathrm{L})e _ t$ have the *exact same* unique stationary solution $Y _ t$ (`Theorem 14.25`) because $\psi(z) = \frac{(1 - cz)\theta(z)}{(1 - cz)\alpha(z)} = \frac{\theta(z)}{\alpha(z)}$! In particular, in $\mathop{\mathrm{ARMA}}\nolimits(1, 1)$ $(1 - \alpha _ 1 \mathrm{L})Y _ t = (1 + \theta _ 1 \mathrm{L})e _ t$ under the white-noise null $ℍ _ 0 : \alpha _ 1 + \theta _ 1 = 0$, every pair $(\alpha _ 1, -\alpha _ 1)$ with $\vert\alpha _ 1\vert \lt 1$ generates $Y _ t = e _ t$, so $(\alpha _ 1, \theta _ 1)$ is completely unidentified on $\lbrace(\alpha _ 1, -\alpha _ 1) : \vert\alpha _ 1\vert \lt 1\rbrace$ and standard Wald/LR tests of $\mathop{\mathrm{ARMA}}\nolimits(1, 1)$ against $\mathop{\mathrm{ARMA}}\nolimits(0, 0)$ fail regular $\chi^2$ asymptotics (Andrews and Ploberger (1996)).

**Note.** Established in Section 14.29 by explicit autocorrelation invariance under reciprocal roots for MA(1), MA(2), and MA(q), and by cancelling lag-polynomial factors for ARMA(1,1) and ARMA(2,2). Section 14.29 Identification. Source passage: Ch_14/Ch_14.md, lines 1262-1262; proof lines 1264-1344; manuscript p. 477-479.

**Note (references).** (1) Andrews, Donald W. K. and Werner Ploberger (1996): “Testing for serial correlation against an ARMA(1, 1) process,” *Journal of the American Statistical Association*, 91, 1331-1342. · [DOI 10.1080/01621459.1996.10477002](https://doi.org/10.1080/01621459.1996.10477002) (2) Ansley, Craig F., W. Allen Spivey, and William J. Wrobleski (1977): “On the structure of moving average processes,” *Journal of Econometrics*, 6, 121-134. · [DOI 10.1016/0304-4076(77)90058-6](https://doi.org/10.1016/0304-4076%2877%2990058-6) (3) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/Identification.lean#L65-L91)

---

### Definition (14.29 AR(p) linear projection form)

**Depends on:** Definition (14.25 AR(p) process and companion matrix)

**Statement.**
Now consider the AR(p) model (14.38). It can be written as

$$
    Y _ {t}=X _ {t}^{\prime} \alpha+e _ {t} \qquad (14.45)
$$

where $\alpha=\left(\alpha _ {0}, \alpha _ {1}, \ldots \alpha _ {p}\right)^{\prime}$ and $X _ {t}=\left(1, Y _ {t-1}, \ldots, Y _ {t-p}\right)^{\prime}$. The MDS assumption implies that $𝔼\left[e _ {t}\right]=0$ and $𝔼\left[X _ {t} e _ {t}\right]=0$. This means that the coefficient $\alpha$ satisfies

$$
    \alpha=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1}\left(𝔼\left[X _ {t} Y _ {t}\right]\right) . \qquad (14.46)
$$

This equation is unique if $𝑸=𝔼\left[X _ {t} X _ {t}^{\prime}\right]$ is positive definite. It turns out that this is generically true so $\alpha$ is unique and identified.

We can extend this result to approximating AR(p) models. That is, consider the equation (14.45) without the assumption that $Y _ {t}$ is necessarily a true AR(p) with a MDS error. Instead, suppose that $Y _ {t}$ is a non-deterministic stationary process. (Recall, non-deterministic means that $\sigma^{2}\gt0$ where $\sigma^{2}$ is the projection error variance (14.19).) We then define the coefficient $\alpha$ as the best linear predictor, which is (14.46). The error $e _ {t}$ is defined by the equation (14.45). This is a linear projection model.

As in the case of any linear projection, the error $e _ {t}$ satisfies $𝔼\left[X _ {t} e _ {t}\right]=0$. This means that $𝔼\left[e _ {t}\right]=0$ and $𝔼\left[Y _ {t-j} e _ {t}\right]=0$ for $j=1, \ldots, p$. However, the error $e _ {t}$ is not necessarily a MDS nor white noise.

**Referenced equations:**

$$
    \sigma^{2}=𝔼\left[e _ {t}^{2}\right] \leq 𝔼\left[Y _ {t}^{2}\right]\lt\infty . \qquad (14.19)
$$

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+e _ {t} \qquad (14.38)
$$

**Note (addendum).** Mathematical completion: Assume $(Y _ t) _ {t \in ℤ}$ is covariance stationary (`Definition 14.1`, $𝔼[Y _ t^2] \lt \infty$), so $X _ t = (1, Y _ {t-1}, \dots, Y _ {t-p})' \in L^2(\Omega; ℝ^{p+1})$ has time-invariant finite second-moment matrix $𝑸 := 𝔼[X _ t X _ t'] \in ℝ^{(p+1) \times (p+1)}$ and cross-moment vector $𝑹 := 𝔼[X _ t Y _ t] \in ℝ^{p+1}$. By finite-dimensional orthogonal projection in $L^2(\Omega, ℱ, ℙ)$, the finite-lag linear projection $𝒫[Y _ t \mid X _ t] := X _ t'\alpha$ always exists as a $ℙ$-a.s. unique random variable in $\mathop{\mathrm{span}}\nolimits\lbrace1, Y _ {t-1}, \dots, Y _ {t-p}\rbrace$ satisfying the Yule-Walker normal equations $𝑸\alpha = 𝑹$ and orthogonality $𝔼[X _ t e _ t] = 0$ ($𝔼[e _ t] = 0$ and $\mathop{\mathrm{cov}}\nolimits(Y _ {t-j}, e _ t) = 0$ for $1 \le j \le p$), and the coefficient vector $\alpha = 𝑸^{-1}𝑹$ is uniquely identified if and only if $𝑸 \gt 0$ is nonsingular (`Theorem 14.27`). Note that when $Y _ t$ is NOT a true $\mathop{\mathrm{AR}}\nolimits(p)$ process, the finite-lag projection error $e _ t = Y _ t - X _ t'\alpha$ is orthogonal to $Y _ {t-1}, \dots, Y _ {t-p}$ but generally correlated with deeper lags $Y _ {t-p-1}, \dots$ AND serially correlated ($\mathop{\mathrm{cov}}\nolimits(e _ t, e _ {t-1}) \ne 0$).

**Note.** Section 14.29 Identification. Source passage: Ch_14/Ch_14.md, lines 1348-1360, 1366-1368; manuscript p. 479.

---

### Theorem 14.27

**Depends on:** Definition (14.25 AR(p) process and companion matrix), Definition (14.29 identification from autocorrelation function), Definition (14.29 AR(p) linear projection form)

**Regime.** stationary AR(p) model (14.38) with MDS/projection error variance 0 < sigma^2 < infty

**Delivers.** positive definiteness Q = E[X_t X_t'] > 0 and uniqueness/identification of alpha

**Statement.**
**Theorem 14.27** In the AR(p) model (14.38), if $0\lt\sigma^{2}\lt\infty$ then $𝑸\gt0$ and $\alpha$ is unique and identified.

**Referenced equations:**

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+e _ {t} \qquad (14.38)
$$

$$
    Y _ {t}=X _ {t}^{\prime} \alpha+e _ {t} \qquad (14.45)
$$

$$
    \alpha=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1}\left(𝔼\left[X _ {t} Y _ {t}\right]\right) . \qquad (14.46)
$$

**Proof.**
If $𝑸$ is singular then there is some $\gamma$ such that $\gamma^{\prime} 𝑸 \gamma=0$. We can normalize $\gamma$ to have a unit coefficient on $Y _ {t-1}$ (or the first non-zero coefficient other than the intercept). We then have that $𝔼\left[\left(Y _ {t-1}-\left(1, Y _ {t-2}, \ldots, Y _ {t-p}\right)^{\prime} \phi\right)^{2}\right]=0$ for some $\phi$, or equivalently $𝔼\left[\left(Y _ {t}-\left(1, Y _ {t-1}, \ldots, Y _ {t-p+1}\right)^{\prime} \phi\right)^{2}\right]=$ 0 . Setting $\beta=\left(\phi^{\prime}, 0\right)^{\prime}$ this implies $𝔼\left[\left(Y _ {t}-\beta^{\prime} X _ {t}\right)^{2}\right]=0$. Since $\alpha$ is the best linear predictor we must have $\beta=\alpha$. This implies $\sigma^{2}=𝔼\left[\left(Y _ {t}-\alpha^{\prime} X _ {t}\right)^{2}\right]=0$. This contradicts the assumption $\sigma^{2}\gt0$. We conclude that $𝑸$ is not singular.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.27): The printed proof on p. 505 is valid once its step $\text{"}\beta = \alpha$" (which presumes uniqueness) is replaced by $\sigma^{2} = \min _ {𝒃}𝔼[(Y _ t - 𝒃^{\prime}X _ t)^{2}] \le 𝔼[(Y _ t - \beta^{\prime}X _ t)^{2}] = 0$. Here is an alternative proof valid for ALL covariance-stationary processes with $\sigma^2 := 𝔼[(Y _ t - 𝒫 _ {t-1}[Y _ t])^2] \gt 0$ (Brockwell and Davis (1991, Proposition 5.1.1); note that the theorem's hypothesis "non-deterministic" means $\sigma^2 \gt 0$, i.e., *not purely deterministic*, since if $\sigma^2 = 0$, e.g. `Example (14.16 oscillatory deterministic component)` $\mu _ t = -\mu _ {t-1}$, then $Y _ {t-1} + Y _ {t-2} = 0$ makes $𝑸$ singular for $p \ge 2$, whereas adding a purely deterministic component $\mu _ t \perp (e _ s)$ to a process with $\sigma^2 \gt 0$ only *increases* $𝑸$ in Loewner order!). *Complete proof*: Assume $(Y _ t) _ {t \in ℤ}$ is covariance stationary (`Definition 14.1`) and not purely deterministic, so the Wold innovation $u _ s := Y _ s - 𝒫 _ {s-1}[Y _ s]$ satisfies $\sigma^2 := 𝔼[u _ s^2] \gt 0$ (`Theorem 14.16`). Clearly $𝑸 = 𝔼[X _ t X _ t']$ is symmetric positive semidefinite ($c'𝑸c = 𝔼[(c'X _ t)^2] \ge 0$). Suppose for contradiction that $c = (c _ 0, c _ 1, \dots, c _ p)' \in ℝ^{p+1} \setminus \lbrace0\rbrace$ satisfies $c'𝑸c = 0$, so $c _ 0 + \sum _ {j=1}^p c _ j Y _ {t-j} = 0$ $ℙ$-a.s. If $c _ 1 = \cdots = c _ p = 0$, then $c _ 0 = 0$, contradicting $c \ne 0$. Thus $\lbrace j \in \lbrace1, \dots, p\rbrace : c _ j \ne 0\rbrace$ is nonempty; let $m := \min\lbrace j \in \lbrace1, \dots, p\rbrace : c _ j \ne 0\rbrace$ be the *smallest* index with $c _ m \ne 0$! Dividing by $-c _ m \ne 0$ gives $Y _ {t-m} = -\frac{c _ 0}{c _ m} - \sum _ {j=m+1}^p \frac{c _ j}{c _ m}Y _ {t-j}$ $ℙ$-a.s. Since the right-hand side belongs to $\mathop{\mathrm{span}}\nolimits\lbrace1, Y _ {t-m-1}, \dots, Y _ {t-p}\rbrace \subseteq ℳ _ {t-m-1}$, we have $Y _ {t-m} \in ℳ _ {t-m-1}$, so $𝒫 _ {t-m-1}[Y _ {t-m}] = Y _ {t-m}$ $ℙ$-a.s. and therefore $u _ {t-m} = Y _ {t-m} - 𝒫 _ {t-m-1}[Y _ {t-m}] = 0$ $ℙ$-a.s., forcing $\sigma^2 = 𝔼[u _ {t-m}^2] = 0$ (`Theorem 14.16`(3))—contradicting $\sigma^2 \gt 0$! Hence $c'𝑸c \gt 0$ for all $c \ne 0$, i.e., $𝑸 \gt 0$ is strictly positive definite and invertible, and $\alpha = 𝑸^{-1}𝔼[X _ t Y _ t]$ is unique.

**Note.** Section 14.29 Identification. Source passage: Ch_14/Ch_14.md, lines 1362-1362; proof lines 2642-2642; manuscript p. 479.

**Note (references).** (1) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/ProjectionIdentification.lean#L169-L177). Also: [`theorem_14_27_wold_innovations`](../../../lean/Hansen_METRICS/Ch14/AutoregressionProjectionLimits.lean#L22-L46), [`theorem_14_27_window`](../../../lean/Hansen_METRICS/Ch14/ProjectionIdentification.lean#L129-L167)

---

### Theorem 14.28

**Depends on:** Definition 14.2, Definition (14.16 deterministic component and non-deterministic process), Definition (14.29 identification from autocorrelation function), Definition (14.29 AR(p) linear projection form), Theorem 14.16, Theorem 14.27

**Regime.** strictly stationary non-deterministic scalar Y_t with E[Y_t^2] < infty; arbitrary lag order p

**Delivers.** positive definiteness Q = E[X_t X_t'] > 0 and identification of best linear projection AR(p) coefficient vector (14.46)

**Statement.**
**Theorem 14.28** If $Y _ {t}$ is strictly stationary, not purely deterministic, and $𝔼\left[Y _ {t}^{2}\right]\lt\infty$, then for any $p, 𝑸=𝔼\left[X _ {t} X _ {t}^{\prime}\right]\gt0$ and thus the coefficient vector (14.46) is identified.

**Referenced equations:**

$$
    \sigma^{2}=𝔼\left[e _ {t}^{2}\right] \leq 𝔼\left[Y _ {t}^{2}\right]\lt\infty . \qquad (14.19)
$$

$$
    \alpha=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1}\left(𝔼\left[X _ {t} Y _ {t}\right]\right) . \qquad (14.46)
$$

**Proof.**
The coefficient $\alpha$ is identified if $𝑸\gt0$. The proof of Theorem 14.27 (presented in Section 14.47) does not make use of the assumption that $Y _ {t}$ is an AR(p) with a MDS error. Rather, it only uses the assumption that $\sigma^{2}\gt0$. This holds in the approximate AR(p) model as well under the assumption that $Y _ {t}$ is non-deterministic. We conclude that any approximating AR(p) is identified.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.28): To apply `Theorem 14.27` directly, assume $(Y _ t) _ {t \in ℤ}$ is covariance stationary (`Definition 14.1`, $𝔼[Y _ t^2] \lt \infty$) in addition to being strictly stationary and not purely deterministic ($\sigma _ {\mathrm{Wold}}^2 := 𝔼[(Y _ t - 𝒫 _ {t-1}[Y _ t])^2] \gt 0$). Note that the text says "not purely deterministic (so that $𝔼[e _ t^2] \gt 0$)", which holds because $\mathop{\mathrm{span}}\nolimits\lbrace1, Y _ {t-1}, \dots, Y _ {t-p}\rbrace \subseteq ℳ _ {t-1}$ implies $\sigma^2 := 𝔼[e _ t^2] \ge \sigma _ {\mathrm{Wold}}^2 \gt 0$! By `Theorem 14.27`, $𝑸 = 𝔼[X _ t X _ t'] \gt 0$ is positive definite and invertible, so $\alpha = 𝑸^{-1}𝔼[X _ t Y _ t] \in ℝ^{p+1}$ is deterministic and uniquely determined, and $e _ t = Y _ t - X _ t'\alpha$ is a deterministic continuous linear transformation $\phi(Y _ t, Y _ {t-1}, \dots, Y _ {t-p}) = Y _ t - \alpha _ 0 - \sum _ {j=1}^p \alpha _ j Y _ {t-j}$ of finite lags of $Y _ t$. Therefore: (1) strict stationarity of $(Y _ t)$ implies strict stationarity of $(e _ t)$ by `Theorem 14.2`, with $\sigma^2 = 𝔼[e _ t^2] \le \mathop{\mathrm{var}}\nolimits[Y _ t] \lt \infty$ by Pythagoras's theorem; (2) if $(Y _ t)$ is also ergodic, $(e _ t)$ is ergodic by `Theorem 14.5`; (3) if $(Y _ t)$ is strong mixing with $\alpha _ Y(\ell) \to 0$, `Theorem 14.12` ($k = p$) gives $\alpha _ e(\ell) \le \alpha _ Y(\ell - p) \to 0$ for $\ell \ge p + 1$ (and if $\sum _ {\ell=1}^\infty \alpha _ Y(\ell)^\theta \lt \infty$ for some ${\theta \gt 0}$, then $\sum _ {\ell=1}^\infty \alpha _ e(\ell)^\theta \le p 4^{-\theta} + \sum _ {m=1}^\infty \alpha _ Y(m)^\theta \lt \infty$).

**Note.** Deduced immediately before the theorem box by noting that the proof of Theorem 14.27 requires only positive projection error variance sigma^2 > 0. Section 14.29 Identification. Source passage: Ch_14/Ch_14.md, lines 1372-1372; proof lines 1370-1370; manuscript p. 479.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/AutoregressionProjectionLimits.lean#L48-L59). Also: [`theorem_14_28`](../../../lean/Hansen_METRICS/Ch14/ProjectionIdentification.lean#L179-L188), [`theorem_14_28_window`](../../../lean/Hansen_METRICS/Ch14/ProjectionIdentification.lean#L190-L198)

---

### Definition (14.30 least squares estimator of AR(p) model)

**Depends on:** Definition (14.29 AR(p) linear projection form)

**Statement.**
We consider estimation of an AR(p) model for stationary, ergodic, and non-deterministic $Y _ {t}$. The model is (14.45) where $X _ {t}=\left(1, Y _ {t-1}, \ldots, Y _ {t-p}\right)^{\prime}$. The coefficient $\alpha$ is defined by projection in (14.46). The error is defined by (14.45) and has variance $\sigma^{2}=𝔼\left[e _ {t}^{2}\right]$. This allows $Y _ {t}$ to follow a true AR(p) process but it is not necessary.

The least squares estimator is

$$
    \widehat{\alpha}=\left(\sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime}\right)^{-1}\left(\sum _ {t=1}^{n} X _ {t} Y _ {t}\right) .
$$

This notation presumes that there are $n+p$ total observations on $Y _ {t}$ from which the first $p$ are used as initial conditions so that $X _ {1}=\left(1, Y _ {0}, Y _ {-1}, \ldots, Y _ {-p+1}\right)$ is defined. Effectively, this redefines the sample period. (An alternative notational choice is to define the periods so the sums range from observations $p+1$ to $n$.)

The least squares residuals are $\widehat{e} _ {t}=Y _ {t}-X _ {t}^{\prime} \widehat{\alpha}$. The error variance can be estimated by $\widehat{\sigma}^{2}=n^{-1} \sum _ {t=1}^{n} \widehat{e} _ {t}^{2}$ or $s^{2}=(n-p-1)^{-1} \sum _ {t=1}^{n} \widehat{e} _ {t}^{2}$.

**Referenced equations:**

$$
    Y _ {t}=X _ {t}^{\prime} \alpha+e _ {t} \qquad (14.45)
$$

$$
    \alpha=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1}\left(𝔼\left[X _ {t} Y _ {t}\right]\right) . \qquad (14.46)
$$

**Note (addendum).** Mathematical completion: Two exact finite-sample facts are fundamental in Lean 4: (1) *Effective sample size and invertibility*: Summing over $t = p, \dots, n$ uses $N := n - p + 1$ observations $(Y _ t, X _ t)$ (requires $n \ge 2p$ so $N \ge p + 1$; note $\big(\frac{1}{N}\sum _ {t=p}^n X _ t X _ t'\big)^{-1}\big(\frac{1}{N}\sum _ {t=p}^n X _ t Y _ t\big) = \big(\sum _ {t=p}^n X _ t X _ t'\big)^{-1}\big(\sum _ {t=p}^n X _ t Y _ t\big)$ cancels $N^{-1}$ vs $n^{-1}$ identically, while $\widehat{\sigma}^2 = n^{-1}\sum _ {t=p}^n \widehat{e} _ t^2$ and $N^{-1}\sum _ {t=p}^n \widehat{e} _ t^2$ differ by $\frac{N}{n} = 1 - \frac{p-1}{n} = 1 + O(n^{-1}){}$), and $\widehat{\alpha}$ is uniquely defined on the event $\lbrace\det(\sum _ {t=p}^n X _ t X _ t') \gt 0\rbrace$, whose probability converges to ${1}$ as $n \to \infty$ whenever $𝑸 \gt 0$ (`Theorem 14.29`). (2) *Finite-sample bias due to failure of strict exogeneity* (Kendall (1954), Marriott and Pope (1954)): Even when $(Y _ t)$ is a true causal $\mathop{\mathrm{AR}}\nolimits(p)$ with i.i.d. $\mathrm{N}(0, \sigma^2)$ innovations $e _ t$ (so $𝔼[e _ t \mid ℱ _ {t-1}] = 0$ holds!), *strict exogeneity* $𝔼[e _ t \mid X _ p, \dots, X _ n] = 0$ FAILS because $e _ t$ enters $Y _ t$, which is a component of future regressor vectors $X _ {t+1}, \dots, X _ n$! Consequently, $\widehat{\alpha}$ is **biased in finite samples**: for a stationary Gaussian $\mathop{\mathrm{AR}}\nolimits(1)$ with intercept ($Y _ t = \alpha _ 0 + \alpha _ 1 Y _ {t-1} + e _ t$, $\vert\alpha _ 1\vert \lt 1$), Kendall (1954) proved $𝔼[\widehat{\alpha} _ 1 - \alpha _ 1] = -\frac{1 + 3\alpha _ 1}{n} + O(n^{-2})$ (downward bias approaching $-4/n$ as $\alpha _ 1 \uparrow 1$, vs $-\frac{2\alpha _ 1}{n} + O(n^{-2})$ without intercept; see also Shaman and Stine (1988) and Pope (1990) for general $\mathop{\mathrm{AR}}\nolimits(p)/\mathop{\mathrm{VAR}}\nolimits(p){}$).

**Note.** Section 14.30 Estimation of Autoregressive Models. Source passage: Ch_14/Ch_14.md, lines 1376-1386; manuscript p. 480.

**Note (references).** (1) Kendall, Maurice G. (1954): “Note on bias in the estimation of autocorrelation,” *Biometrika*, 41, 403-404. · [DOI 10.1093/biomet/41.3-4.403](https://doi.org/10.1093/biomet/41.3-4.403) (2) Marriott, F. H. C. and J. A. Pope (1954): “Bias in the estimation of autocorrelations,” *Biometrika*, 41, 390-402. · [DOI 10.1093/biomet/41.3-4.390](https://doi.org/10.1093/biomet/41.3-4.390) (3) Pope, A. L. (1990). "Biases of estimators in multivariate non-Gaussian autoregressions." Journal of Time Series Analysis 11(3), 249–258. · [DOI 10.1111/j.1467-9892.1990.tb00056.x](https://doi.org/10.1111/j.1467-9892.1990.tb00056.x) (4) Shaman, Paul and Robert A. Stine (1988): “The bias of autoregressive coefficient estimators,” *Journal of the American Statistical Association*, 83, 842-848. · [DOI 10.1080/01621459.1988.10478672](https://doi.org/10.1080/01621459.1988.10478672)

---

### Theorem 14.29

**Depends on:** Definition 14.2, Definition (14.7 ergodicity), Definition (14.16 deterministic component and non-deterministic process), Definition (14.29 AR(p) linear projection form), Definition (14.30 least squares estimator of AR(p) model), Theorem 14.5, Theorem 14.9, Theorem 14.28

**Regime.** strictly stationary, ergodic, non-deterministic scalar Y_t with E[Y_t^2] < infty; arbitrary lag order p

**Delivers.** consistency alpha_hat ->\_p alpha and sigma_hat^2 ->\_p sigma^2 as n -> infty

**Statement.**
**Theorem 14.29** If $Y _ {t}$ is strictly stationary, ergodic, not purely deterministic, and $𝔼\left[Y _ {t}^{2}\right]\lt\infty$, then for any $p, \widehat{\alpha} \xrightarrow[p]{ } \alpha$ and $\widehat{\sigma}^{2} \xrightarrow[p]{ } \sigma^{2}$ as $n \rightarrow \infty$.

**Referenced equations:**

$$
    Y _ {t}=X _ {t}^{\prime} \alpha+e _ {t} \qquad (14.45)
$$

$$
    \alpha=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1}\left(𝔼\left[X _ {t} Y _ {t}\right]\right) . \qquad (14.46)
$$

**Proof.**
If $Y _ {t}$ is strictly stationary and ergodic then so are $X _ {t} X _ {t}^{\prime}$ and $X _ {t} Y _ {t}$. They have finite means if $𝔼\left[Y _ {t}^{2}\right]\lt\infty$. Under these assumptions the Ergodic Theorem implies that

$$
    \frac{1}{n} \sum _ {t=1}^{n} X _ {t} Y _ {t} \underset{p}{\longrightarrow} 𝔼\left[X _ {t} Y _ {t}\right] \qquad (14.47)
$$

and

$$
    \frac{1}{n} \sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime} \underset{p}{\longrightarrow} 𝔼\left[X _ {t} X _ {t}^{\prime}\right]=𝑸 .
$$

Theorem 14.28 shows that $𝑸\gt0$. Combined with the continuous mapping theorem we see that

$$
    \widehat{\alpha}=\left(\frac{1}{n} \sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime}\right)^{-1}\left(\frac{1}{n} \sum _ {t=1}^{n} X _ {t} Y _ {t}\right) \xrightarrow[p]{ }\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1} 𝔼\left[X _ {t} Y _ {t}\right]=\alpha .
$$

It is straightforward to show that $\widehat{\sigma}^{2}$ is consistent as well.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.29): Note first that $\sigma _ {\mathrm{Wold}}^2 \gt 0$ ("not purely deterministic") is guaranteed by `Theorem 14.27` to make $𝑸 = 𝔼[X _ t X _ t'] \gt 0$ invertible. Complete the two steps omitted at the end of the printed proof on p. 505: (1) *Boundary index adjustment* $t = p, \dots, n$ *vs* $t = 1, \dots, n$: By `Theorem 14.5`, $W _ t := X _ t X _ t'$ and $U _ t := X _ t Y _ t$ are strictly stationary and ergodic with $𝔼\Vert W _ t\Vert _ F \le 1 + 2p(𝔼[Y _ 0^2])^{1/2} + p^2𝔼[Y _ 0^2] \lt \infty$ and $𝔼\Vert U _ t\Vert \lt \infty$. Applying the Ergodic Theorem (`Theorem 14.9`) to $\frac{1}{n - p + 1}\sum _ {t=p}^n W _ t$ (shifted by $p - 1$ steps, which has the identical law as $\frac{1}{N}\sum _ {s=1}^N W _ s$ for $N = n - p + 1 \to \infty$) and multiplying by $\frac{n - p + 1}{n} \to 1$ yields $\widehat{𝑸} := \frac{1}{n}\sum _ {t=p}^n X _ t X _ t' \xrightarrow{p} 𝑸 \gt 0$ and $\frac{1}{n}\sum _ {t=p}^n X _ t Y _ t \xrightarrow{p} 𝔼[X _ t Y _ t] = 𝑸\alpha$. Since $\det : ℝ^{(p+1)\times(p+1)} \to ℝ$ is continuous and $\det(𝑸) \gt 0$, $ℙ(\widehat{𝑸} \text{ is invertible}) \ge ℙ(\det(\widehat{𝑸}) \gt \frac{1}{2}\det(𝑸)) \to 1$, and the Continuous Mapping Theorem (`Theorem 6.6`) on $\mathop{\mathrm{GL}}\nolimits _ {p+1}(ℝ)$ gives $\widehat{\alpha} = \widehat{𝑸}^{-1}\big(\frac{1}{n}\sum _ {t=p}^n X _ t Y _ t\big) \xrightarrow{p} 𝑸^{-1}𝑸\alpha = \alpha$. (2) *Complete proof of* $\widehat{\sigma}^2 \xrightarrow{p} \sigma^2$: Write $\widehat{e} _ t = Y _ t - X _ t'\widehat{\alpha} = e _ t - X _ t'(\widehat{\alpha} - \alpha)$. Squaring and averaging over $t = p, \dots, n$ gives the exact algebraic expansion $\widehat{\sigma}^2 = \frac{1}{n}\sum _ {t=p}^n \widehat{e} _ t^2 = \frac{1}{n}\sum _ {t=p}^n e _ t^2 - 2(\widehat{\alpha} - \alpha)'\big(\frac{1}{n}\sum _ {t=p}^n X _ t e _ t\big) + (\widehat{\alpha} - \alpha)'\widehat{𝑸}(\widehat{\alpha} - \alpha)$. By `Theorem 14.28` and `Theorem 14.5`, $(e _ t^2) _ {t \in ℤ}$ and $(X _ t e _ t) _ {t \in ℤ}$ are strictly stationary and ergodic with $𝔼[e _ t^2] = \sigma^2 \lt \infty$ and $𝔼\Vert X _ t e _ t\Vert \le (𝔼\Vert X _ t\Vert^2)^{1/2}(𝔼[e _ t^2])^{1/2} \lt \infty$ ($𝔼[X _ t e _ t] = 0$), so `Theorem 14.9` gives $\frac{1}{n}\sum _ {t=p}^n e _ t^2 \xrightarrow{p} \sigma^2$ and $\frac{1}{n}\sum _ {t=p}^n X _ t e _ t \xrightarrow{p} 0$. Since $\widehat{\alpha} - \alpha \xrightarrow{p} 0$ and $\widehat{𝑸} \xrightarrow{p} 𝑸$, Slutsky's theorem / `Theorem 6.6` yields $\widehat{\sigma}^2 \xrightarrow{p} \sigma^2 - 0 + 0 = \sigma^2$.

**Note.** Derived immediately preceding the theorem box via Theorem 14.5, the Ergodic Theorem (Theorem 14.9), Theorem 14.28, and the continuous mapping theorem. Section 14.30 Estimation of Autoregressive Models. Source passage: Ch_14/Ch_14.md, lines 1408-1408; proof lines 1388-1406; manuscript p. 480.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/ARConsistency.lean#L42-L181)

---

### Theorem 14.30

**Depends on:** Definition 14.4, Definition (14.25 AR(p) process and companion matrix), Definition (14.29 AR(p) linear projection form), Definition (14.30 least squares estimator of AR(p) model), Theorem 14.11, Theorem 14.23, Theorem 14.24, Theorem 14.27, Theorem 14.29, Result (Minkowski's Inequality B.34), Result (Cauchy-Schwarz Inequality B.32)

**Regime.** correctly specified AR(p) model (14.38) with all roots of alpha(z) outside the unit circle, MDS error E[e_t &#124; F\_{t-1}] = 0, E[e_t^4] < infty, and E[e_t^2] > 0

**Delivers.** asymptotic normality sqrt(n)(alpha_hat - alpha) ->\_d N(0, V) with sandwich covariance V = Q^{-1} Sigma Q^{-1}, Sigma = E[X_t X_t' e_t^2]

**Statement.**
**Theorem 14.30** If $Y _ {t}$ follows the AR(p) model (14.38), all roots of $a(z)$ lie outside the unit circle, $𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=0, 𝔼\left[e _ {t}^{4}\right]\lt\infty$, and $𝔼\left[e _ {t}^{2}\right]\gt0$, then as $n \rightarrow \infty$, $\sqrt{n}(\widehat{\alpha}-\alpha) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, 𝑽)$ where $𝑽=𝑸^{-1} \Sigma 𝑸^{-1}$.

**Referenced equations:**

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+\cdots+\alpha _ {p} Y _ {t-p}+e _ {t} \qquad (14.38)
$$

$$
    \alpha(\mathrm{L})=1-\alpha _ {1} \mathrm{\nobreakspace L}-\alpha _ {2} \mathrm{\nobreakspace L}^{2}-\cdots-\alpha _ {p} \mathrm{\nobreakspace L}^{p} . \qquad (14.39)
$$

$$
    Y _ {t}=X _ {t}^{\prime} \alpha+e _ {t} \qquad (14.45)
$$

**Proof.**
Specifically, we assume that the error $e _ {t}$ is a MDS. An important implication of the MDS assumption is that since $X _ {t}=\left(1, Y _ {t-1}, \ldots, Y _ {t-p}\right)^{\prime}$ is part of the information set $ℱ _ {t-1}$, by the conditioning theorem,

$$
    𝔼\left[X _ {t} e _ {t} \mid ℱ _ {t-1}\right]=X _ {t} 𝔼\left[e _ {t} \mid ℱ _ {t-1}\right]=0 .
$$

Thus $X _ {t} e _ {t}$ is a MDS. It has a finite variance if $e _ {t}$ has a finite fourth moment. To see this, by Theorem 14.24, $Y _ {t}=\mu+\sum _ {j=0}^{\infty} b _ {j} e _ {t-j}$ with $\sum _ {j=0}^{\infty}\left\vert b _ {j}\right\vert\lt\infty$. Using Minkowski's Inequality,

$$
    \left(𝔼\left\vert Y _ {t}\right\vert^{4}\right)^{1 / 4} \leq \sum _ {j=0}^{\infty}\left\vert b _ {j}\right\vert\left(𝔼\left\vert e _ {t-j}\right\vert^{4}\right)^{1 / 4}\lt\infty .
$$

Thus $𝔼\left[Y _ {t}^{4}\right]\lt\infty$. The Cauchy-Schwarz inequality then shows that $𝔼\left\Vert X _ {t} e _ {t}\right\Vert^{2}\lt\infty$. We can then apply the martingale difference CLT (Theorem 14.11) to see that

$$
    \frac{1}{\sqrt{n}} \sum _ {t=1}^{n} X _ {t} e _ {t} \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}(0, \Sigma)
$$

where $\Sigma=𝔼\left[X _ {t} X _ {t}^{\prime} \mkern0mu e _ {t}^{2}\right]$.

**Note (printed slip).** The statement prints 'all roots of $a(z)$ lie outside the unit circle' with Latin italic $a(z)$; read $\alpha(z)$, the autoregressive polynomial defined in (14.39).

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.30): Verify every hypothesis and step in the printed proof on pp. 505–506 for Lean 4 formalization: (1) *Why* $(e _ t) _ {t \in ℤ}$ *and* $(u _ t) _ {t \in ℤ}$ *are strictly stationary and ergodic*: Here $Y _ t = X _ t'\alpha + e _ t$ is a true $\mathop{\mathrm{AR}}\nolimits(p)$ with $𝔼[e _ t \mid ℱ _ {t-1}] = 0$ for $ℱ _ {t-1} = \sigma(Y _ {t-1}, Y _ {t-2}, \dots)$, where $(Y _ t) _ {t \in ℤ}$ is assumed strictly stationary, ergodic, not purely deterministic ($\sigma^2 = 𝔼[e _ t^2] \gt 0$, so $𝑸 = 𝔼[X _ t X _ t'] \gt 0$ by `Theorem 14.27`), and $𝔼[Y _ t^4] \lt \infty$ (note: by `Theorem 14.23` and `Theorem 14.24`, causal stationarity already forces all roots of $\alpha(z) = 0$ to lie outside the unit circle unless $e _ t$ were non-causal, which is ruled out here because $e _ t = Y _ t - 𝔼[Y _ t \mid ℱ _ {t-1}]$ is $ℱ _ t$-measurable with $𝔼[e _ t \mid ℱ _ {t-1}] = 0$, hence IS the Wold innovation!). Because $e _ t = Y _ t - X _ t'\alpha$ and $u _ t = X _ t e _ t$ are Borel-measurable finite-lag functions of $(Y _ t, Y _ {t-1}, \dots, Y _ {t-p})$, `Theorem 14.5` proves $(u _ t) _ {t \in ℤ}$ is strictly stationary and ergodic. (2) *MDS property and fourth-moment finiteness of* $\Sigma = 𝔼[X _ t X _ t' e _ t^2]$: Because $X _ t = (1, Y _ {t-1}, \dots, Y _ {t-p})'$ is $ℱ _ {t-1}$-measurable and $e _ t$ is $ℱ _ t$-measurable, $u _ t = X _ t e _ t$ is $ℱ _ t$-measurable. By Minkowski's inequality in $L^4$, $\Vert e _ t\Vert _ 4 = \Vert Y _ t - \alpha _ 0 - \sum _ {j=1}^p \alpha _ j Y _ {t-j}\Vert _ 4 \le \vert\alpha _ 0\vert + \big(1 + \sum _ {j=1}^p \vert\alpha _ j\vert\big)\Vert Y _ 0\Vert _ 4 \lt \infty$, and $\Vert X _ t\Vert _ 4 \le 1 + p\Vert Y _ 0\Vert _ 4 \lt \infty$; by Cauchy-Schwarz (`Result (Cauchy-Schwarz Inequality B.32)`), $𝔼\Vert u _ t\Vert^2 = 𝔼[\Vert X _ t\Vert^2 e _ t^2] \le (𝔼\Vert X _ t\Vert^4)^{1/2}(𝔼[e _ t^4])^{1/2} \lt \infty$, so $\mathop{\mathrm{tr}}\nolimits(\Sigma) = 𝔼\Vert u _ t\Vert^2 \lt \infty$ (and $𝔼\Vert u _ t\Vert \lt \infty$). Pulling $ℱ _ {t-1}$-measurable $X _ t$ out of conditional expectation yields $𝔼[u _ t \mid ℱ _ {t-1}] = X _ t𝔼[e _ t \mid ℱ _ {t-1}] = 0$ $ℙ$-a.s., so $(u _ t, ℱ _ t)$ is a strictly stationary, ergodic $L^2$-MDS (`Definition 14.4`). (3) *Boundary* $t = p, \dots, n$ *vs* $t = 1, \dots, n$: Applying `Theorem 14.11` to shifted $(u _ {s+p-1}) _ {s=1}^{n-p+1}$ gives $(n - p + 1)^{-1/2}\sum _ {t=p}^n X _ t e _ t \xrightarrow{d} \mathrm{N}(0, \Sigma)$; since $\sqrt{\frac{n - p + 1}{n}} \to 1$, Slutsky's theorem gives $n^{-1/2}\sum _ {t=p}^n X _ t e _ t \xrightarrow{d} \mathrm{N}(0, \Sigma)$, and combining $\widehat{𝑸}^{-1} \xrightarrow{p} 𝑸^{-1}$ (`Theorem 14.29`) via Slutsky's theorem / `Theorem 6.7` yields $\sqrt{n}(\widehat{\alpha} - \alpha) = \widehat{𝑸}^{-1}\big(n^{-1/2}\sum _ {t=p}^n X _ t e _ t\big) \xrightarrow{d} \mathrm{N}(0, 𝑸^{-1}\Sigma 𝑸^{-1})$. Note that under conditional heteroskedasticity, $𝔼[Y _ t^4] \lt \infty$ can fail even when $Y _ t$ is covariance stationary (`Definition (14.10 conditional heteroskedasticity and conditional variance)`: Gaussian $\mathop{\mathrm{ARCH}}\nolimits(1)$ errors with $\alpha _ 1^{\mathrm{ARCH}} \in [1/\sqrt{3}, 1)$ have $𝔼[Y _ t^2] \lt \infty$ yet $𝔼[e _ t^4] = \infty$, causing $\Sigma = \infty$ and non-normal stable-law limits!).

**Note.** Derived in Section 14.31 preceding the theorem box by verifying that X_t e_t is a square-integrable MDS and applying Theorem 14.11. Section 14.31 Asymptotic Distribution of Least Squares Estimator. Source passage: Ch_14/Ch_14.md, lines 1436-1436; proof lines 1416-1434; manuscript p. 481.

**Note (machine verification):** [Lean 4 proof, with an added condition](../../../lean/Hansen_METRICS/Ch14/AutoregressionLimit.lean#L63-L184). Added: the series is the stationary solution of its recursion, written as a moving average with summable coefficients. The recursion alone also has nonstationary solutions. Also: [`theorem_14_30_projection`](../../../lean/Hansen_METRICS/Ch14/AutoregressionProjectionLimits.lean#L62-L165)

---

### Theorem 14.31

**Depends on:** Definition 14.5, Definition (14.29 AR(p) linear projection form), Definition (14.30 least squares estimator of AR(p) model), Theorem 14.30

**Regime.** conditional homoskedasticity E[e_t^2 &#124; F\_{t-1}] = sigma^2; inherited: Theorem 14.30

**Delivers.** asymptotic normality sqrt(n)(alpha_hat - alpha) ->\_d N(0, V^0) with simplified covariance V^0 = sigma^2 Q^{-1}

**Statement.**
**Theorem 14.31** Under the assumptions of Theorem 14.30, if in addition $𝔼\left[e _ {t}^{2} \mid ℱ _ {t-1}\right]=\sigma^{2}$, then as $n \rightarrow \infty, \sqrt{n}(\widehat{\alpha}-\alpha) \underset{d}{\longrightarrow} \mathrm{\nobreakspace N}\left(0, 𝑽^{0}\right)$ where $𝑽^{0}=\sigma^{2} 𝑸^{-1}$.

**Proof.**
In cross-section regression we found that the covariance matrix simplifies under the assumption of conditional homoskedasticity. The same occurs in the time series context. Assume that the error is a homoskedastic MDS:

$$
    \begin{aligned}
    𝔼\left[e _ {t} \mid ℱ _ {t-1}\right] & =0 \cr
    𝔼\left[e _ {t}^{2} \mid ℱ _ {t-1}\right] & =\sigma^{2} .
    \end{aligned}
$$

In this case

$$
    \Sigma=𝔼\left[X _ {t} X _ {t}^{\prime} 𝔼\left[e _ {t}^{2} \mid ℱ _ {t-1}\right]\right]=𝑸 \sigma^{2}
$$

and the asymptotic distribution simplifies.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.31): Under the stated hypotheses of `Theorem 14.30` plus conditional homoskedasticity $𝔼[e _ t^2 \mid ℱ _ {t-1}] = \sigma^2$ $ℙ$-a.s., since $X _ t X _ t'$ is $ℱ _ {t-1}$-measurable and integrable ($𝔼\Vert X _ t X _ t'\Vert _ F = 𝔼\Vert X _ t\Vert^2 \lt \infty$), the law of iterated expectations gives $\Sigma = 𝔼[X _ t X _ t' e _ t^2] = 𝔼\big[X _ t X _ t'𝔼[e _ t^2 \mid ℱ _ {t-1}]\big] = \sigma^2 𝔼[X _ t X _ t'] = \sigma^2𝑸$, whence $𝑽 = 𝑸^{-1}(\sigma^2𝑸)𝑸^{-1} = 𝑸^{-1}\sigma^2$. *Important Lean-4 / `StatLean` sharpening*: Under conditional homoskedasticity $𝔼[e _ t^2 \mid ℱ _ {t-1}] = \sigma^2 \lt \infty$, the fourth-moment hypothesis $𝔼[Y _ t^4] \lt \infty$ inherited from `Theorem 14.30` can actually be weakened to **finite second moments** $𝔼[Y _ t^2] \lt \infty$ (Brockwell and Davis (1991, Theorem 8.1.1), Anderson (1959), Lai and Wei (1982))! Indeed, when $𝔼[e _ t^2 \mid ℱ _ {t-1}] = \sigma^2$, Tonelli's theorem for nonnegative conditional expectations already gives $𝔼\Vert X _ t e _ t\Vert^2 = 𝔼\big[\Vert X _ t\Vert^2 𝔼[e _ t^2 \mid ℱ _ {t-1}]\big] = \sigma^2 𝔼\Vert X _ t\Vert^2 = \sigma^2(1 + p𝔼[Y _ 0^2]) \lt \infty$ WITHOUT needing $𝔼[Y _ t^4] \lt \infty$, so $(u _ t = X _ t e _ t, ℱ _ t)$ directly satisfies all hypotheses of the ergodic MDS CLT (`Theorem 14.11`) under $𝔼[Y _ t^2] \lt \infty$ alone!

**Note.** Derived immediately before the theorem box in Section 14.32 by simplifying Sigma = Q sigma^2 under conditional homoskedasticity. Section 14.32 Distribution Under Homoskedasticity. Source passage: Ch_14/Ch_14.md, lines 1459-1459; proof lines 1442-1457; manuscript p. 481.

**Note (references).** (1) Anderson, Theodore W. (1959): “On asymptotic distributions of estimates of parameters of stochastic difference equations,” *The Annals of Mathematical Statistics*, 30, 676-687. · [DOI 10.1214/aoms/1177706198](https://doi.org/10.1214/aoms/1177706198) (2) Brockwell, Peter J. and Richard A. Davis (1991): *Time Series: Theory and Methods*, Second Edition, Springer-Verlag. · [DOI 10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4) (3) Lai, Tze Leung and Ching Zong Wei (1982): “Least squares estimates in stochastic regression models with applications to identification and control of dynamic systems,” *The Annals of Statistics*, 10, 154-166. · [DOI 10.1214/aos/1176345697](https://doi.org/10.1214/aos/1176345697)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/AutoregressionProjectionLimits.lean#L168-L208). Also: [`theorem_14_31`](../../../lean/Hansen_METRICS/Ch14/HomoskedasticAR.lean#L40-L73)

---

### Theorem 14.32

**Depends on:** Definition 14.2, Definition (14.7 ergodicity), Definition (14.12 strong mixing and beta-mixing), Definition (14.13 long-run variance), Definition (14.29 AR(p) linear projection form), Definition (14.30 least squares estimator of AR(p) model), Theorem 14.15, Theorem 14.28

**Regime.** strictly stationary and ergodic scalar Y_t with E&#124;Y_t&#124;^r < infty for some r > 4 and strong mixing coefficients satisfying sum\_{ell=1}^infty alpha(ell)^{1-4/r} < infty; best linear projection AR(p) coefficients alpha in (14.46)

**Delivers.** convergence of score long-run variance Omega = sum\_{ell=-infty}^infty E[X\_{t-ell} X_t' e_t e\_{t-ell}] and asymptotic normality sqrt(n)(alpha_hat - alpha) ->\_d N(0, Q^{-1} Omega Q^{-1})

**Statement.**
**Theorem 14.32** Assume that $Y _ {t}$ is strictly stationary, ergodic, and for some $r\gt$ 4, $𝔼\left\vert Y _ {t}\right\vert^{r}\lt\infty$ and the mixing coefficients satisfy $\sum _ {\ell=1}^{\infty} \alpha(\ell)^{1-4 / r}\lt\infty$. Let $\alpha$ be defined as the best linear projection coefficients (14.46) from an AR(p) model with projection errors $e _ {t}$. Let $\widehat{\alpha}$ be the least squares estimator of $\alpha$. Then

$$
    \Omega=\sum _ {\ell=-\infty}^{\infty} 𝔼\left[X _ {t-\ell} X _ {t}^{\prime} e _ {t} e _ {t-\ell}\right]
$$

is convergent and $\sqrt{n}(\widehat{\alpha}-\alpha) \xrightarrow[d]{ } \mathrm{N}(0, 𝑽)$ as $n \rightarrow \infty$, where $𝑽=𝑸^{-1} \Omega 𝑸^{-1}$.

**Referenced equations:**

$$
    \alpha=\left(𝔼\left[X _ {t} X _ {t}^{\prime}\right]\right)^{-1}\left(𝔼\left[X _ {t} Y _ {t}\right]\right) . \qquad (14.46)
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 14.32): Note first an implicit non-degeneracy hypothesis required for $𝑸 = 𝔼[X _ t X _ t'] \gt 0$ to be invertible: when $p = 0$ ($X _ t = 1$), $𝑸 = [1] \gt 0$ always holds, whereas when $p \ge 1$, invertibility of $𝑸$ requires $(Y _ t) _ {t \in ℤ}$ not to be purely deterministic ($\sigma _ {\mathrm{Wold}}^2 = 𝔼[(Y _ t - 𝒫 _ {t-1}[Y _ t])^2] \gt 0$, `Theorem 14.27`; e.g., if $Y _ t \equiv \mu$ is constant, $𝑸$ has rank $1 \lt p + 1$!). *Complete proof* (under strict stationarity, $\sigma _ {\mathrm{Wold}}^2 \gt 0$ when $p \ge 1$, $𝔼\vert Y _ t\vert^r \lt \infty$ for some $r \gt 4$, and $\sum _ {\ell=1}^\infty \alpha _ Y(\ell)^{1 - 4/r} \lt \infty$): (1) Because $\sum _ {\ell=1}^\infty \alpha _ Y(\ell)^{1 - 4/r} \lt \infty$ implies $\lim _ {\ell \to \infty} \alpha _ Y(\ell) = 0$, $(Y _ t) _ {t \in ℤ}$ is ergodic by `Theorem 14.8`, and $𝔼\vert Y _ t\vert^r \lt \infty$ ($r \gt 4$) implies $𝔼[Y _ t^2] \lt \infty$ by Lyapunov's inequality. By `Theorem 14.27` and `Theorem 14.29`, $𝑸 = 𝔼[X _ t X _ t'] \gt 0$ is invertible, $\alpha = 𝑸^{-1}𝔼[X _ t Y _ t]$ is uniquely defined with $𝔼[X _ t e _ t] = 0$, and $\widehat{𝑸} = \frac{1}{n}\sum _ {t=p}^n X _ t X _ t' \xrightarrow{p} 𝑸$. (2) Define $u _ t := X _ t e _ t = X _ t(Y _ t - X _ t'\alpha) \in ℝ^{p+1}$ for all $t \in ℤ$. Because $u _ t = g(Y _ t, Y _ {t-1}, \dots, Y _ {t-p})$ is a Borel-measurable function of $p + 1$ lags of $Y _ t$, $(u _ t) _ {t \in ℤ}$ is strictly stationary (`Theorem 14.2`) with $𝔼[u _ t] = 0$, and `Theorem 14.12` gives $\alpha _ u(\ell) \le \alpha _ Y(\ell - p)$ for all $\ell \ge p + 1$. (3) Set $s := r/2 \gt 2$. By Cauchy-Schwarz and Minkowski's inequality in $L^r$, $(𝔼\Vert u _ t\Vert^s)^{1/s} = (𝔼[\Vert X _ t\Vert^{r/2}\vert e _ t\vert^{r/2}])^{2/r} \le (𝔼\Vert X _ t\Vert^r)^{1/r}(𝔼\vert e _ t\vert^r)^{1/r} \lt \infty$ (since $\Vert X _ t\Vert _ r \le 1 + p\Vert Y _ 0\Vert _ r \lt \infty$ and $\Vert e _ t\Vert _ r \le \vert\alpha _ 0\vert + (1 + \sum _ {j=1}^p \vert\alpha _ j\vert)\Vert Y _ 0\Vert _ r \lt \infty$). Moreover, $1 - \frac{2}{s} = 1 - \frac{4}{r} \gt 0$, so $\sum _ {\ell=1}^\infty \alpha _ u(\ell)^{1 - 2/s} \le p 4^{-(1 - 4/r)} + \sum _ {m=1}^\infty \alpha _ Y(m)^{1 - 4/r} \lt \infty$! (4) Therefore $(u _ t) _ {t \in ℤ}$ satisfies all hypotheses of the multivariate mixing CLT (`Theorem 14.15` with exponent $s = r/2 \gt 2$), yielding absolute summability $\sum _ {\ell=-\infty}^\infty \Vert 𝔼[u _ t u _ {t-\ell}']\Vert _ F \lt \infty$ (so $\Omega = \sum _ {\ell=-\infty}^\infty 𝔼[X _ t e _ t e _ {t-\ell} X _ {t-\ell}'] \ge 0$ converges absolutely) and $(n - p + 1)^{-1/2}\sum _ {t=p}^n X _ t e _ t \xrightarrow{d} \mathrm{N}(0, \Omega)$. Multiplying by $\sqrt{\frac{n-p+1}{n}} \to 1$ and pre-multiplying by $\widehat{𝑸}^{-1} \xrightarrow{p} 𝑸^{-1}$ via Slutsky's theorem / `Theorem 6.7` concludes $\sqrt{n}(\widehat{\alpha} - \alpha) = \widehat{𝑸}^{-1}\big(n^{-1/2}\sum _ {t=p}^n X _ t e _ t\big) \xrightarrow{d} \mathrm{N}(0, 𝑸^{-1}\Omega 𝑸^{-1})$.

**Note.** Section 14.33 Asymptotic Distribution Under General Dependence. Source passage: Ch_14/Ch_14.md, lines 1479-1485; manuscript p. 482.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/MixingAutoregression.lean#L27-L120)

---

### Definition (14.34 covariance matrix estimators for AR(p))

**Depends on:** Definition (14.30 least squares estimator of AR(p) model)

**Statement.**
Under the assumption of correct specification covariance matrix estimation is identical to the cross-section case. The asymptotic covariance matrix estimator under homoskedasticity is

$$
    \begin{aligned}
    \widehat{𝑽}^{0} & =\widehat{\sigma}^{2} \widehat{𝑸}^{-1} \cr
    \widehat{𝑸} & =\frac{1}{n} \sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime}
    \end{aligned}
$$

The estimator $s^{2}$ may be used instead of $\widehat{\sigma}^{2}$.

The heteroskedasticity-robust asymptotic covariance matrix estimator is

$$
    \widehat{𝑽}=\widehat{𝑸}^{-1} \widehat{\Sigma} \widehat{𝑸}^{-1} \qquad (14.48)
$$

where

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {t=1}^{n} X _ {t} X _ {t}^{\prime} \widehat{e} _ {t}^{2} .
$$

Degree-of-freedom adjustments may be made as in the cross-section case though a theoretical justification has not been developed.

Standard errors $s\left(\widehat{\alpha} _ {j}\right)$ for individual coefficient estimates can be formed by taking the scaled diagonal elements of $\widehat{𝑽}$.

**Note (addendum).** Mathematical completion: On the event $\lbrace\widehat{𝑸} \gt 0\rbrace$ (which holds w.p.a. 1 under `Theorem 14.29`), $\widehat{𝑽}^0 = \widehat{𝑸}^{-1}\widehat{\sigma}^2 \ge 0$ is symmetric positive semidefinite (strictly positive definite iff $\widehat{\sigma}^2 \gt 0$, i.e. $Y _ t$ is not an exact fit on $t = p, \dots, n$), and $\widehat{\Sigma} = \frac{1}{n}\sum _ {t=p}^n X _ t X _ t'\widehat{e} _ t^2 \ge 0$ is symmetric positive semidefinite ($c'\widehat{\Sigma}c = \frac{1}{n}\sum _ {t=p}^n (c'X _ t)^2 \widehat{e} _ t^2 \ge 0$), so $\widehat{𝑽} = \widehat{𝑸}^{-1}\widehat{\Sigma}\widehat{𝑸}^{-1} \ge 0$ is positive semidefinite (and strictly positive definite iff $\lbrace X _ t \widehat{e} _ t : p \le t \le n\rbrace$ spans $ℝ^{p+1}$). Under projection misspecification (`Theorem 14.32`) where $e _ t$ is serially correlated ($\sum _ {\ell \ne 0} 𝔼[X _ t e _ t e _ {t-\ell} X _ {t-\ell}'] \ne 𝟎$), $\widehat{\Sigma} \xrightarrow{p} 𝔼[X _ t X _ t' e _ t^2] \ne \Omega$, so BOTH $\widehat{𝑽}^0$ and $\widehat{𝑽}$ are inconsistent for $𝑽 = 𝑸^{-1}\Omega 𝑸^{-1}$, necessitating a HAC estimator (`Definition (14.35 HAC and Newey-West covariance matrix estimators)`).

**Note.** Section 14.34 Covariance Matrix Estimation. Source passage: Ch_14/Ch_14.md, lines 1491-1516; manuscript p. 483.

---

[Previous part](part_06.md) · [Next part](part_08.md)
