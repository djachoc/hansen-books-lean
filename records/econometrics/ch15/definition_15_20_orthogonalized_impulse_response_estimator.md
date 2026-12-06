[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.20 orthogonalized impulse response estimator)

**Depends on:** Definition (15.9 VAR least squares estimator), Definition (15.15 plug-in VAR impulse response estimator), Definition (15.18 orthogonalized shocks and Cholesky recursive structure), Definition (15.19 orthogonalized and cumulative orthogonalized impulse response functions)

**Statement.**
We first estimate the VAR(p) model by least squares. This gives us the coefficient matrices $\widehat{𝑨}$ and the error covariance matrix $\widehat{\Sigma}$. From the latter we apply the Cholesky decomposition $\widehat{𝑩}=\mathop{\mathrm{chol}}\nolimits(\widehat{\Sigma})$ so that $\widehat{\Sigma}=\widehat{𝑩} \widehat{𝑩}^{\prime}$. (See Section A.16 for the algorithm.) The orthogonalized impulse response estimators are

$$
    \widehat{\mathrm{OIRF}}(h)=\widehat{\Theta} _ {h} \widehat{𝑩}=\widehat{\theta} _ {i h}^{\prime} \widehat{b} _ {j} .
$$

The estimator $\widehat{\mathop{\mathrm{OIRF}}\nolimits}(h)$ is a nonlinear function of $\widehat{𝑨}$ and $\widehat{\Sigma}$. It is asymptotically normally distributed by the delta method. This allows for explicit calculation of asymptotic standard errors. These can be used to form asymptotic confidence intervals for the impulse responses.

**Referenced equations:**

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {t=1}^{n} \widehat{e} _ {t} \widehat{e} _ {t}^{\prime} . \qquad (15.8)
$$

$$
    𝑩=\mathop{\mathrm{chol}}\nolimits(\Sigma) . \qquad (15.16)
$$

**Note (printed slip).** The display prints $\widehat{\mathrm{OIRF}}(h) = \widehat{\Theta} _ h \widehat{𝑩} = \widehat{\theta} _ {ih}^{\prime} \widehat{b} _ j$, equating the $m \times m$ matrix estimator $\widehat{\Theta} _ h \widehat{𝑩}$ to its scalar $(i, j)$ element $\widehat{\mathrm{OIRF}} _ {ij}(h) = \widehat{\theta} _ {ih}^{\prime} \widehat{b} _ j$.

**Note (addendum).** Mathematical completion: Existence and differentiability of $\widehat{𝑩} = \mathop{\mathrm{chol}}\nolimits(\widehat{\Sigma})$ require $\widehat{\Sigma} \gt 0$, which holds with probability approaching ${1}$ whenever ${\Sigma \gt 0}$ (`Theorem 15.9`) because the positive definite cone $\mathrm{Sym} _ {++}^m$ is open in $\mathrm{Sym}^m$ and $\mathop{\mathrm{chol}}\nolimits : \mathrm{Sym} _ {++}^m \to ℒ _ {++}^m$ is $C^{\infty}$ with Fréchet differential solving $(\mathrm{d}𝑩)𝑩^{\prime} + 𝑩(\mathrm{d}𝑩)^{\prime} = \mathrm{d}\Sigma$ (Lütkepohl (2005, Proposition 3.6)). Applying the Delta method (`Theorem 6.8`) to $\widehat{\mathop{\mathrm{OIRF}}\nolimits}(h) = g _ h(\widehat{𝑨})\mathop{\mathrm{chol}}\nolimits(\widehat{\Sigma})$ requires the **joint** asymptotic normality of $(\sqrt{n}(\widehat{\boldsymbol{\alpha}} - \boldsymbol{\alpha}), \sqrt{n}\thinspace\mathop{\mathrm{vech}}\nolimits(\widehat{\Sigma} - \Sigma))$ (necessitating finite fourth moments $𝔼\Vert e _ t\Vert^4 \lt \infty$ so $\widehat{\Sigma}$ is $\sqrt{n}$-asymptotically normal): under i.i.d. innovations (or MDS innovations with constant conditional second, third, and fourth moments and zero conditional third moments), the slope estimator $\widehat{\boldsymbol{\alpha}} = \mathop{\mathrm{vec}}\nolimits([\widehat{𝑨} _ 1, \dots, \widehat{𝑨} _ p])$ and $\mathop{\mathrm{vech}}\nolimits(\widehat{\Sigma})$ are asymptotically independent (Lütkepohl (2005, Proposition 3.2)—note the intercept $\widehat{a} _ 0$ can covary with $\mathop{\mathrm{vech}}\nolimits(\widehat{\Sigma})$ under skewed innovations, as in Kilian (1998, Section III), but $\widehat{\Theta} _ h$ does not depend on $\widehat{a} _ 0$), whereas under conditional heteroskedasticity $\widehat{\boldsymbol{\alpha}}$ and $\mathop{\mathrm{vech}}\nolimits(\widehat{\Sigma})$ have nonzero asymptotic covariance and require a joint GMM/MDS Delta method or recursive wild bootstrap (Gonçalves and Kilian (2004, Theorem 3.1)). Rank-degeneracy also occurs at $h = 0$ for strictly upper-triangular Cholesky entries $\widehat{b} _ {ij} \equiv 0$ ($i \lt j$), which have identically zero variance.

**Note.** Stata's `irf graph oirf` and `irf graph coirf` commands plot orthogonalized and cumulative orthogonalized impulse responses scaled to a one-standard-deviation shock. Section 15.20 Orthogonalized Impulse Response Estimation. Source passage: Ch_15/Ch_15.md, lines 721-727; manuscript p. 529.

**Note (references).** (1) Gonçalves, Sílvia and Lutz Kilian (2004): “Bootstrapping autoregressions with conditional heteroskedasticity of unknown form,” *Journal of Econometrics*, 123, 89-120. · [DOI 10.1016/j.jeconom.2003.10.030](https://doi.org/10.1016/j.jeconom.2003.10.030) (2) Kilian, L. (1998). "Small-sample confidence intervals for impulse response functions." The Review of Economics and Statistics 80(2), 218–230. · [DOI 10.1162/003465398557465](https://doi.org/10.1162/003465398557465) (3) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1)
