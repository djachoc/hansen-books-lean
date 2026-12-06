[Econometrics: records](../README.md) / [`ch27`](README.md)

### Definition (27.7 censored quantile regression estimator)

**Depends on:** Definition (27.7 censored least absolute deviations estimator), Definition 24.2

**Statement.**
Powell (1986) extended CLAD to censored quantile regression (CQR). The model is

$$
    \begin{aligned}
    Y^{\ast} & =X^{\prime} \beta+e \cr
    ℚ _ {\tau}[e \mid X] & =0 \cr
    Y & =\max \left(Y^{\ast}, 0\right)
    \end{aligned}
$$

for $\tau \in(0,1)$. The equivariance property implies that the conditional quantile function for $Y$ is

$$
    ℚ _ {\tau}[Y \mid X]=\max \left(X^{\prime} \beta, 0\right) .
$$

The CQR criterion is

$$
    M _ {n}(\beta ; \tau)=\frac{1}{n} \sum _ {i=1}^{n} \rho _ {\tau}\left(Y _ {i}-\max \left(X _ {i}^{\prime} \beta, 0\right)\right)
$$

where $\rho _ {\tau}(u)$ is the check function (24.10). The CQR estimator minimizes this criterion

$$
    \widehat{\beta} _ {\mathrm{CQR}}(\tau)=\underset{\beta}{\mathop{\mathrm{argmin}}\nolimits} M _ {n}(\beta ; \tau) .
$$

As for CLAD, the criterion is not globally concave so numerical minimization is not guarenteed to converge to the global minimum.

**Referenced equations:**

$$
    \begin{aligned}
    \rho _ {\tau}(x) & =\left\lbrace\begin{array}{cc}
    -x(1-\tau) & x\lt0 \cr
    x \tau & x \geq 0
    \end{array}\right.  \qquad (24.10)\cr
    & =x(\tau-\mathbb{1}\lbrace x\lt0\rbrace) .
    \end{aligned}
$$

**Note (printed slip).** The closing sentence prints 'the criterion is not globally concave so numerical minimization is not guarenteed to converge to the global minimum'; read 'not globally convex' (convexity is the property needed for minimization of $M _ n(\beta; \tau){}$).

**Note (addendum).** Mathematical completion: Because the check loss satisfies $\vert\rho _ {\tau}(u) - \rho _ {\tau}(v)\vert \le \max(\tau, 1 - \tau)\vert u - v\vert \le \vert u - v\vert$, the recentered population criterion $\bar{M}(\beta; \tau) := 𝔼[\rho _ {\tau}(Y - \max(X'\beta, 0)) - \rho _ {\tau}(Y - \max(X'\beta _ {\tau}, 0))]$ is finite and continuous on $ℝ^{k}$ under $𝔼\Vert X\Vert \lt \infty$ alone, without requiring $𝔼\vert Y\vert \lt \infty$. Let $e _ {\tau} := Y^{\ast} - X'\beta _ {\tau}$ have conditional CDF $F _ {\tau}(\cdot \mid X)$ with $F _ {\tau}(0 \mid X) = \tau$ and conditional density $f _ {\tau}(e \mid x)$ continuous in $e$ near ${0}$ and bounded above by $D \lt \infty$. Under i.i.d. sampling on a compact parameter space $ℬ \subset ℝ^{k}$ with $\beta _ {\tau} \in \mathop{\mathrm{int}}\nolimits(ℬ)$, $𝔼\Vert X\Vert^{2} \lt \infty$, $ℙ[X'\beta _ {\tau} = 0] = 0$, and positive definiteness of the uncensored sub-population Hessian $𝑸 _ {\tau}^{\mathrm{c}} := 𝔼[\mathbb{1}\lbrace X'\beta _ {\tau} \gt 0\rbrace f _ {\tau}(0 \mid X)XX'] \gt 0$ (the censored analog of (24.18) in `Theorem 24.3`, which entails $ℙ[X'\beta _ {\tau} \gt 0] \gt 0$ and full regressor rank on $\lbrace X'\beta _ {\tau} \gt 0\rbrace$), $\beta _ {\tau}$ uniquely minimizes $\bar{M}(\beta; \tau)$ (Powell (1986, Theorem 1)), and the a.e. score $\psi _ {\mathrm{CQR}}(Y, X, \beta) = -X\mathbb{1}\lbrace X'\beta \gt 0\rbrace(\tau - \mathbb{1}\lbrace Y \lt X'\beta\rbrace)$ has square-integrable envelope $\Vert X\Vert$ and VC/monotone-index structure (`Theorem 22.6`; compare `Theorem 24.4`), yielding $\sqrt{n}(\widehat{\beta} _ {\mathrm{CQR}}(\tau) - \beta _ {\tau}) \xrightarrow{d} \mathrm{N}(0, (𝑸 _ {\tau}^{\mathrm{c}})^{-1}\Omega _ {\tau}^{\mathrm{c}}(𝑸 _ {\tau}^{\mathrm{c}})^{-1})$ where $\Omega _ {\tau}^{\mathrm{c}} = \tau(1 - \tau)𝔼[\mathbb{1}\lbrace X'\beta _ {\tau} \gt 0\rbrace XX']$ (Powell (1986, Theorem 2)).

**Note.** Identification and conventional asymptotic inference for CLAD and CQR require $ℙ[X'\beta \gt 0] \gt 0$ and full rank of the quantile design matrix restricted to the uncensored sub-population $\lbrace X'\beta \gt 0\rbrace$. Section 27.7 CLAD and CQR Estimators. Source passage: Ch_27/Ch_27.md, lines 292-320; manuscript p. 861.

**Note (references).** (1) Powell, James L. (1986): “Censored regression quantiles,” *Journal of Econometrics*, 32, 143-155. · [DOI 10.1016/0304-4076(86)90016-3](https://doi.org/10.1016/0304-4076%2886%2990016-3)
