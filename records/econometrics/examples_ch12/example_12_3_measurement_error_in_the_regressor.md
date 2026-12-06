[Econometrics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.3 measurement error in the regressor)

**Depends on:** Definition (12.2 structural equation and endogeneity), Result (12.2 inconsistency and endogeneity bias of OLS)

**Statement.**
**Example: Measurement error in the regressor.** Suppose that ( $Y, Z$ ) are joint random variables, $𝔼[Y \mid Z]=Z^{\prime} \beta$ is linear, and $\beta$ is the structural parameter. $Z$ is not observed. Instead we observe $X=Z+u$ where $u$ is a $k \times 1$ measurement error, independent of $e$ and $Z$. This is an example of a latent variable model, where "latent" refers to an unobserved structural variable.

The model $X=Z+u$ with $Z$ and $u$ independent and $𝔼[u]=0$ is known as **classical measurement error**. This means that $X$ is a noisy but unbiased measure of $Z$.

By substitution we can express $Y$ as a function of the observed variable $X$.

$$
    Y=Z^{\prime} \beta+e=(X-u)^{\prime} \beta+e=X^{\prime} \beta+v
$$

where $v=e-u^{\prime} \beta$. This means that ( $Y, X$ ) satisfy the linear equation

$$
    Y=X^{\prime} \beta+v
$$

with an error $v$. But this error is not a projection error. Indeed,

$$
    𝔼[X v]=𝔼\left[(Z+u)\left(e-u^{\prime} \beta\right)\right]=-𝔼\left[u u^{\prime}\right] \beta \neq 0
$$

if ${\beta \neq 0}$ and $𝔼\left[u u^{\prime}\right] \neq 0$. As we learned in the previous section, if $𝔼[X v] \neq 0$ then least squares estimation will be inconsistent.

We can calculate the form of the projection coefficient (which is consistently estimated by least squares). For simplicity suppose that $k=1$. We find

$$
    \beta^{\ast}=\beta+\frac{𝔼[X v]}{𝔼\left[X^{2}\right]}=\beta\left(1-\frac{𝔼\left[u^{2}\right]}{𝔼\left[X^{2}\right]}\right) .
$$

Since $𝔼\left[u^{2}\right] / 𝔼\left[X^{2}\right]\lt1$ the projection coefficient shrinks the structural parameter $\beta$ towards zero. This is called **measurement error bias** or **attenuation bias**.

To illustrate, Figure 12.1(a) displays the impact of measurement error on the regression line. The three solid points are pairs $(Y, Z)$ which are measured without error. The regression function drawn through these three points is marked as "No Measurement Error". The six open circles mark pairs $(Y, X)$ where $X=Z+u$ with $u=\lbrace+1,-1\rbrace$. Thus $X$ is a mis-measured version of $Z$. The six open circles spread the joint distribution along the x-axis, but not along the y-axis. The regression line drawn for these six points is marked as "With Measurement Error". You can see that the latter regression line is flattened relative to the original regression function. This is the attenuation bias due to measurement error.

*[Figure 12.1: image not reproduced; see manuscript p. 334.]*
Figure 12.1: Examples of Endogeneity

**Note (addendum).** Mathematical completion: Three precision extensions complete the classical measurement-error analysis (`Result (12.2 inconsistency and endogeneity bias of OLS)`): (1) *Centered slope versus uncentered projection*: In an equation with an intercept $Y = \alpha + Z^{\ast}\beta _ {1} + e$ where observed $X = Z^{\ast} + u$ has $\mathop{\mathrm{Cov}}\nolimits(Z^{\ast}, u) = 0$, $\mathop{\mathrm{Cov}}\nolimits(Z^{\ast}, e) = \mathop{\mathrm{Cov}}\nolimits(u, e) = 0$, $\sigma _ {Z^{\ast}}^{2} := \mathop{\mathrm{Var}}\nolimits(Z^{\ast}) \gt 0$, and $\sigma _ {u}^{2} := \mathop{\mathrm{Var}}\nolimits(u) \gt 0$, the population linear projection slope on $X$ equals $\beta _ {1}^{\ast} = \frac{\mathop{\mathrm{Cov}}\nolimits(X, Y)}{\mathop{\mathrm{Var}}\nolimits(X)} = \beta _ {1}\frac{\sigma _ {Z^{\ast}}^{2}}{\sigma _ {Z^{\ast}}^{2} + \sigma _ {u}^{2}} = \beta _ {1}\lambda$, where the *reliability ratio* $\lambda := \frac{\sigma _ {Z^{\ast}}^{2}}{\sigma _ {Z^{\ast}}^{2} + \sigma _ {u}^{2}} \in (0, 1)$ strictly attenuates $\beta _ {1}^{\ast}$ toward zero (the text's uncentered formula $\beta(1 - 𝔼[u^{2}]/𝔼[X^{2}])$ implicitly assumes $𝔼[Z] = 0$ or no intercept; note $𝔼[u^{2}]/𝔼[X^{2}] = 𝔼[u^{2}]/(𝔼[Z^{2}] + 𝔼[u^{2}]) \lt 1$ requires $𝔼[Z^{2}] \gt 0$, and in Figure 12.1(a) with $Z \in \lbrace-1, 0, 1\rbrace$, $Y = Z$, and independent Rademacher $u \in \lbrace-1, +1\rbrace$, $𝔼[Z^{2}] = 2/3$ and $𝔼[u^{2}] = 1$ attenuate the slope from ${1}$ to $\frac{2/3}{5/3} = 0.4$). (2) *Multivariate contamination (*$k \gt 1$): When $X = Z + u \in ℝ^{k}$ with $𝔼[ZZ^{\prime}] \gt 0$ and $\Sigma _ {uu} := 𝔼[uu^{\prime}] \ge 0$, $\beta^{\ast} = (𝔼[ZZ^{\prime}] + \Sigma _ {uu})^{-1}𝔼[ZZ^{\prime}]\beta = \big(𝑰 _ {k} - (𝔼[ZZ^{\prime}] + \Sigma _ {uu})^{-1}\Sigma _ {uu}\big)\beta$; even if only the first coordinate $X _ {1}$ is measured with error ($\Sigma _ {uu} = \mathop{\mathrm{diag}}\nolimits(\sigma _ {u _ {1}}^{2}, 0){}$), correlation $𝔼[Z _ {1}Z _ {2}^{\prime}] \neq 0$ transmits bias to the OLS coefficients of the *perfectly measured* regressors $Z _ {2}$! (3) *Contrast with non-classical measurement error*: Under Berkson / optimal-forecast error $Z = X + \eta$ where $𝔼[\eta \mid X] = 0$ (e.g., $X = 𝔼[Z \mid ℐ]$ is a rational expectation), $Y = X^{\prime}\beta + (\eta^{\prime}\beta + e)$ satisfies $𝔼[\eta^{\prime}\beta + e \mid X] = 0$, producing *zero* attenuation bias in OLS of $Y$ on $X$; conversely, under mean-reverting non-classical error $X = Z^{\ast} + u$ with $\mathop{\mathrm{Cov}}\nolimits(Z^{\ast}, u) \lt 0$, $\beta _ {1}^{\ast} = \beta _ {1}\frac{\sigma _ {Z^{\ast}}^{2} + \mathop{\mathrm{Cov}}\nolimits(Z^{\ast}, u)}{\sigma _ {Z^{\ast}}^{2} + 2\mathop{\mathrm{Cov}}\nolimits(Z^{\ast}, u) + \sigma _ {u}^{2}}$ can over-attenuate or even reverse the sign of $\beta _ {1}$ when $\mathop{\mathrm{Cov}}\nolimits(Z^{\ast}, u) \lt -\sigma _ {Z^{\ast}}^{2}$ (Bound, Brown, and Mathiowetz (2001, Section 2.1)).

**Note.** Defines classical measurement error $X = Z + u$ and derives measurement error (attenuation) bias in scalar OLS. Section 12.3 Examples. Source passage: Ch_12/Ch_12.md, lines 64-99; manuscript p. 333.

**Note (references).** (1) Bound, John, Charles Brown, and Nancy Mathiowetz (2001): “Measurement error in survey data,” in James J. Heckman and Edward E. Leamer (editors) *Handbook of Econometrics*, Volume 5, 3705-3843, North Holland. · [DOI 10.1016/s1573-4412(01)05012-7](https://doi.org/10.1016/s1573-4412%2801%2905012-7)
