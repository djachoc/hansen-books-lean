[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.16 local projection impulse response estimator)

**Depends on:** Definition (15.5 impulse response function), Definition (15.14 h-step predictive VAR), Definition (15.14 least squares predictive VAR estimator)

**Statement.**
The method is as follows. For each horizon $h$ estimate a predictive regression (15.12) to obtain the leading coefficient matrix estimator $\widehat{𝑩} _ {1}$. The estimator is $\widehat{\mathrm{IRF}}(h)=\widehat{𝑩} _ {1}$ and is known as the **local projection** estimator.

**Referenced equations:**

$$
    Y _ {t+h}=b _ {0}+𝑩 _ {1} Y _ {t}+\cdots+𝑩 _ {p} Y _ {t-p+1}+u _ {t} . \qquad (15.12)
$$

$$
    Y _ {t+h}=\widehat{b} _ {0}+\widehat{𝑩} _ {1} Y _ {t}+\cdots+\widehat{𝑩} _ {p} Y _ {t-p+1}+\widehat{u} _ {t} . \qquad (15.13)
$$

**Note (addendum).** Mathematical completion: At horizon $h = 1$, the predictive regression (15.13) is identically the $\mathop{\mathrm{VAR}}\nolimits(p)$ regression (shifted by one index), so $\widehat{\mathop{\mathrm{IRF}}\nolimits} _ {\mathrm{LP}}(1) \equiv \widehat{𝑨} _ 1 \equiv \widehat{\mathop{\mathrm{IRF}}\nolimits} _ {\mathrm{VAR}}(1)$ in every finite sample. For $h \ge 2$, if the true data-generating process is a stationary $\mathop{\mathrm{VAR}}\nolimits(p)$ (`Theorem 15.12`), both $\widehat{𝑩} _ 1$ and $g _ h(\widehat{𝑨})$ are consistent for $\Theta _ h$ (`Theorem 15.9`, `Theorem 15.13`), with the plug-in $\mathop{\mathrm{VAR}}\nolimits(p)$ estimator achieving smaller asymptotic variance under conditional homoskedasticity by Cramér-Rao / Gaussian MLE efficiency (Lütkepohl (2005, Proposition 3.4)). More generally, Plagborg-Møller and Wolf (2021, Proposition 1) prove that in population with unrestricted infinite lag order ($p = \infty$), local projections and VARs identify the *exact same* linear projection impulse responses even when the underlying process is non-invertible or nonlinear; for *finite* lag length $p \lt \infty$ under $\mathop{\mathrm{VAR}}\nolimits(p)$ misspecification, $\widehat{𝑩} _ 1$ estimates the direct $p$-lag projection coefficient rather than $\Theta _ h$, trading lower misspecification bias at horizon $h$ against larger estimation variance (Kilian and Lütkepohl (2017, Section 12.8)). Note also that structural LP inference still requires estimating a structural impact matrix $𝑩$ (via VAR residuals, Cholesky, or external instruments) and applying a joint Delta-method or block/wild bootstrap covariance adjustment.

**Note.** Introduced by Jordà (2005); motivated by the identity $\Theta _ h = 𝑩 _ 1$ under a VAR($p$) process and requiring Newey-West standard errors because the $h$-step predictive error is serially correlated. Section 15.16 Local Projection Estimator. Source passage: Ch_15/Ch_15.md, lines 560-560; manuscript p. 525.

**Note (references).** (1) Jordà, Òscar (2005): “Estimation and inference of impulse responses by local projections,” *American Economic Review*, 95, 161-182. · [DOI 10.1257/0002828053828518](https://doi.org/10.1257/0002828053828518) (2) Kilian, Lutz and Helmut Lütkepohl: (2017): *Structural Vector Autoregressive Analysis*, Cambridge University Press. · [DOI 10.1017/9781108164818](https://doi.org/10.1017/9781108164818) (3) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (4) Plagborg-Møller, Mikkel and Christian K. Wolf (2021): “Local projections and VARs estimate the same impulse responses,” *Econometrica*, 89, 955-980. · [DOI 10.3982/ecta17813](https://doi.org/10.3982/ecta17813)
