[Econometrics: records](../README.md) / [`ch14`](README.md)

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
