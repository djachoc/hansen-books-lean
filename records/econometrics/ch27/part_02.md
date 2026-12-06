[Econometrics: records](../README.md) / [`ch27`](../ch27.md) / part 2 of 2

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

---

### Result (27.9 sample selection CEF under normal selection error)

**Depends on:** Definition (27.3 inverse Mills ratio), Exercise 27.7

**Regime.** latent linear regression Y = X'beta + e with E[e &#124; X] = 0, binary selection S = 1{X'gamma + u > 0}, linear projection e = rho u + varepsilon with (e, u) independent of X, u and varepsilon mutually independent, and u ~ N(0, 1)

**Delivers.** selected-sample conditional expectation E[Y &#124; X, S = 1] = X'beta + rho lambda(X'gamma)

**Statement.**
To understand the effect of sample selection it is useful to view sampling as a two-stage process. In the first stage the random variables $(Y, X)$ are drawn. In the second stage the pair is either selected into the sample $(S=1)$ or unobserved $(S=0)$. The sample then consists of the pairs $(Y, X)$ for which $S=1$. Suppose that the variables satisfy the latent regression model $Y=X^{\prime} \beta+e$ with $𝔼[e \mid X]=0$.

To understand this further suppose that selection can be modelled as $S=\mathbb{1}\left\lbrace X^{\prime} \gamma+u\gt0\right\rbrace$ for some error $u$.

Given this framework we can write the CEF of $Y$ in the selected sample as

$$
    𝔼[Y \mid X, S=1]=X^{\prime} \beta+𝔼\left[e \mid u\gt-X^{\prime} \gamma\right] .
$$

Let $e=\rho u+\varepsilon$ be the projection of $e$ on $u$. Suppose that the errors are independent of $X$, and $u$ and $\varepsilon$ are mutually independent. Then the above expression equals

$$
    𝔼[Y \mid X, S=1]=X^{\prime} \beta+\rho 𝔼\left[u \mid u\gt-X^{\prime} \gamma\right]=X^{\prime} \beta+\rho g\left(X^{\prime} \gamma\right)
$$

for some function $g(u)$. When $u \sim \mathrm{\nobreakspace N}(0,1), g(u)=\phi(u) / \Phi(u)=\lambda(u)$ (see Exercise 27.7) so the expression equals

$$
    𝔼[Y \mid X, S=1]=X^{\prime} \beta+\rho \lambda\left(X^{\prime} \gamma\right) . \qquad (27.6)
$$

**Proof.**
Then the CEF in the observed (selected) sample is

$$
    𝔼[Y \mid X, S=1]=X^{\prime} \beta+𝔼[e \mid X, S=1] .
$$

Given this framework we can write the CEF of $Y$ in the selected sample as

$$
    𝔼[Y \mid X, S=1]=X^{\prime} \beta+𝔼\left[e \mid u\gt-X^{\prime} \gamma\right] .
$$

Let $e=\rho u+\varepsilon$ be the projection of $e$ on $u$. Suppose that the errors are independent of $X$, and $u$ and $\varepsilon$ are mutually independent. Then the above expression equals

$$
    𝔼[Y \mid X, S=1]=X^{\prime} \beta+\rho 𝔼\left[u \mid u\gt-X^{\prime} \gamma\right]=X^{\prime} \beta+\rho g\left(X^{\prime} \gamma\right)
$$

for some function $g(u)$. When $u \sim \mathrm{\nobreakspace N}(0,1), g(u)=\phi(u) / \Phi(u)=\lambda(u)$ (see Exercise 27.7) so the expression equals

$$
    𝔼[Y \mid X, S=1]=X^{\prime} \beta+\rho \lambda\left(X^{\prime} \gamma\right) . \qquad (27.6)
$$

**Note (addendum).** Mathematical completion (exact hypotheses and omitted derivation of $g(u) = \lambda(u){}$): Defining the $L^{2}$ linear projection $e = \rho u + \varepsilon$ requires $𝔼[e^{2}] \lt \infty$, giving $\rho = \mathop{\mathrm{cov}}\nolimits(e, u)/\mathop{\mathrm{var}}\nolimits(u) = 𝔼[eu]$ and $𝔼[\varepsilon] = 𝔼[e] - \rho 𝔼[u] = 0$ since $u \sim \mathrm{N}(0, 1)$ (or more generally $𝔼\vert e\vert \lt \infty$ with linear conditional mean $𝔼[e \mid u] = \rho u$). Because $(e, u) \perp X$ and $u \sim \mathrm{N}(0, 1)$, the selection probability $ℙ[S = 1 \mid X = x] = ℙ[u \gt -x'\gamma] = 1 - \Phi(-x'\gamma) = \Phi(x'\gamma) \gt 0$ is strictly positive for every $x \in ℝ^{k}$, so conditioning on $\lbrace S = 1\rbrace$ is everywhere well-defined and $𝔼[e \mid X = x, S = 1] = 𝔼[e \mid u \gt -x'\gamma]$; note also that mutual independence $u \perp \varepsilon$ can be relaxed to mean independence $𝔼[\varepsilon \mid u] = 0$ a.s., since by the law of iterated expectations $𝔼[\varepsilon \mid u \gt -c] = \Phi(c)^{-1}𝔼[𝔼[\varepsilon \mid u]\mathbb{1}\lbrace u \gt -c\rbrace] = 0$. To supply the normal-truncation calculation deferred to `Exercise 27.7`, for $u \sim \mathrm{N}(0, 1)$ and any $c = x'\gamma \in ℝ$, using $\phi'(t) = -t\phi(t)$, $\lim _ {t \to \infty}\phi(t) = 0$, and symmetry $\phi(-c) = \phi(c)$, $1 - \Phi(-c) = \Phi(c)$ (`hansen_2022_probabilitystatistics :: Result (5.2 standard normal symmetry)`, `hansen_2022_probabilitystatistics :: Theorem 5.8`), we compute $g(c) = 𝔼[u \mid u \gt -c] = \frac{\int _ {-c}^{\infty}t\phi(t)\thinspace dt}{ℙ[u \gt -c]} = \frac{[-\phi(t)] _ {-c}^{\infty}}{1 - \Phi(-c)} = \frac{\phi(-c)}{\Phi(c)} = \frac{\phi(c)}{\Phi(c)} = \lambda(c)$, completing (27.6). Differentiating (27.6) with respect to $x$ yields the selected-sample marginal effect $\frac{\partial}{\partial x}𝔼[Y \mid X = x, S = 1] = \beta + \rho\lambda'(x'\gamma)\gamma = \beta - \rho\lambda(x'\gamma)(x'\gamma + \lambda(x'\gamma))\gamma$, which can either attenuate or amplify $\beta$ according to the signs of $\rho$ and $\gamma$.

**Note.** The conditioning and projection steps are interwoven with the model assumptions in Section 27.9, and the final normal-truncation evaluation invokes Exercise 27.7. For the step $g(u) = \phi(u)/\Phi(u) = \lambda(u)$ when $u \sim \mathrm{N}(0, 1)$, the text cites Exercise 27.7, which is marked UNVERIFIED (an exercise posed without a solution). Section 27.9 Sample Selection Bias. Source passage: Ch_27/Ch_27.md, lines 343-343, 351-351, 353-369; proof lines 344-348, 353-369; manuscript p. 862-863.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch27/NormalCensoringAndSelection.lean#L420-L434). Also: [`result_27_9_sample_selection_cef_normal_meanIndep`](../../../lean/Hansen_METRICS/Ch27/NormalCensoringAndSelection.lean#L543-L573)

---

### Definition (27.10 Heckman sample selection model)

**Depends on:** none

**Statement.**
Suppose that the observations $\left\lbrace Y _ {i}, X _ {i}, Z _ {i}\right\rbrace$ are a random sample where $Y$ is a selected variable (such as wage, which is only observed if a person has wage income). Heckman's approach is to build a joint model of the full sample (not just the selected sample) and use this to estimate the model parameters.

Heckman's model is

$$
    \begin{aligned}
    Y^{\ast} & =X^{\prime} \beta+e \cr
    S^{\ast} & =Z^{\prime} \gamma+u \cr
    S & =\mathbb{1}\left\lbrace S^{\ast}\gt0\right\rbrace \cr
    Y & =\left\lbrace\begin{array}{cl}
    Y^{\ast} & \text { if } S=1 \cr
    \text { missing } & \text { if } S=0
    \end{array}\right.
    \end{aligned}
$$

with

$$
    \binom{e}{u} \sim \mathrm{\nobreakspace N}\left(0,\left(\begin{array}{cc}
    \sigma^{2} & \sigma _ {21} \cr
    \sigma _ {21} & 1
    \end{array}\right)\right) .
$$

The model specifies that the latent variables $Y^{\ast}$ and $S^{\ast}$ are linear in regressors $X$ and $Z$ with structural errors $e$ and $u$. The variable $S$ indicates *selection* and follows a probit equation. The variable $Y$ equals the latent variable $Y^{\ast}$ if selected $(S=1)$ and otherwise is missing. The model specifies that the errors are jointly normal with covariance $\sigma _ {21}$. The variance of $u$ is not identified so is normalized to equal 1.

**Note (addendum).** Mathematical completion: Three structural premises omitted from the displayed equations are required for downstream identification and estimation: (1) *Conditional joint normality*: the error law holds conditionally on all regressors, $(e, u)' \mid (X, Z) \sim \mathrm{N}(0, \Sigma _ {eu})$ (equivalently $(e, u) \perp (X, Z){}$), justifying conditioning on $(X, Z, S = 1)$ in (27.7) and in the joint likelihood. (2) *Covariance positive definiteness*:

$$
    \Sigma _ {eu} = \begin{pmatrix} \sigma^{2} & \sigma _ {21} \cr \sigma _ {21} & 1 \end{pmatrix} \ge 0
$$

requires $\sigma^{2} \ge \sigma _ {21}^{2}$, and nondegeneracy of the bivariate normal density in `Definition (27.10 Heckman maximum likelihood estimator)` requires $\det(\Sigma _ {eu}) = \sigma^{2} - \sigma _ {21}^{2} \gt 0$, i.e., ${\sigma \gt 0}$ and ${\vert\rho\vert \lt 1}$ where $\rho := \sigma _ {21}/\sigma \in (-1, 1)$ is the structural error correlation ($\sigma _ {21} = \rho\sigma$). (3) *Scale normalization and data representation*: if $S^{\ast} = Z'\tilde{\gamma} + \tilde{u}$ with $\mathop{\mathrm{var}}\nolimits(\tilde{u}) = \sigma _ {u}^{2} \gt 0$ and $\mathop{\mathrm{cov}}\nolimits(e, \tilde{u}) = \tilde{\sigma} _ {21}$, then $\mathbb{1}\lbrace S^{\ast} \gt 0\rbrace = \mathbb{1}\lbrace Z'(\tilde{\gamma}/\sigma _ {u}) + \tilde{u}/\sigma _ {u} \gt 0\rbrace$, making $(\beta, \tilde{\gamma}, \sigma^{2}, \tilde{\sigma} _ {21}, \sigma _ {u}^{2})$ observationally equivalent to $(\beta, \tilde{\gamma}/\sigma _ {u}, \sigma^{2}, \tilde{\sigma} _ {21}/\sigma _ {u}, 1)$ (`Result (25.4 scale non-identification and identified parameters)`); formally, each i.i.d. draw is $(S _ {i}, S _ {i}Y _ {i}^{\ast}, X _ {i}, Z _ {i})$ (or $Y _ {i} \in \mathrm{Option}\thinspace ℝ$), with $(S _ {i}, X _ {i}, Z _ {i})$ observed for all $i = 1, \dots, n$.

**Note.** Section 27.10 Heckman's Model. Source passage: Ch_27/Ch_27.md, lines 384-409; manuscript p. 863-864.

---

### Result (27.10 selected sample CEF in Heckman model)

**Depends on:** Definition (27.3 inverse Mills ratio), Result (27.9 sample selection CEF under normal selection error), Definition (27.10 Heckman sample selection model)

**Regime.** Heckman sample selection model with Y* = X'beta + e, S = 1{Z'gamma + u > 0}, Y = Y* if S = 1, and (e, u) jointly normal N(0, [[sigma^2, sigma_21], [sigma_21, 1]]) conditional on (X, Z)

**Delivers.** selected-sample conditional expectation E[Y &#124; X, Z, S = 1] = X'beta + sigma_21 lambda(Z'gamma)

**Statement.**
Based on the same calculations as discussed in the previous section, the CEF of $Y$ in the selected sample is

$$
    𝔼[Y \mid X, Z, S=1]=X^{\prime} \beta+\sigma _ {21} \lambda\left(Z^{\prime} \gamma\right) \qquad (27.7)
$$

where $\lambda(x)$ is the inverse Mills ratio.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of (27.7) and selected-sample conditional variance): Assume

$$
    (e, u)' \mid (X, Z) \sim \mathrm{N}\bigl(0, \begin{pmatrix} \sigma^{2} & \sigma _ {21} \cr \sigma _ {21} & 1 \end{pmatrix}\bigr)
$$

with $\sigma^{2} \ge \sigma _ {21}^{2}$ (so $\sigma _ {21} = \rho\sigma$ with $\rho \in [-1, 1]$ when ${\sigma \gt 0}$). Conditional on $(X, Z) = (x, z)$, $u \sim \mathrm{N}(0, 1)$, so $\lbrace S = 1\rbrace = \lbrace u \gt -z'\gamma\rbrace$ has strictly positive probability $ℙ[S = 1 \mid X = x, Z = z] = 1 - \Phi(-z'\gamma) = \Phi(z'\gamma) \gt 0$. Applying `hansen_2022_probabilitystatistics :: Theorem 5.16` (with $\Sigma _ {uu} = 1 \gt 0$) and `hansen_2022_probabilitystatistics :: Theorem 5.13` to $(e, u)'$ conditional on $(X, Z)$ yields the orthogonal decomposition $e = \sigma _ {21}u + \varepsilon$ where $\varepsilon := e - \sigma _ {21}u \sim \mathrm{N}(0, \sigma^{2} - \sigma _ {21}^{2})$ satisfies $\mathop{\mathrm{cov}}\nolimits(\varepsilon, u) = \sigma _ {21} - \sigma _ {21} = 0$ and hence $\varepsilon \perp u$ conditional on $(X, Z)$ (including the boundary case $\sigma^{2} = \sigma _ {21}^{2}$ where $\varepsilon = 0$ a.s.). Since $Y = X'\beta + \sigma _ {21}u + \varepsilon$ on $\lbrace S = 1\rbrace$ and $(e, u) \perp (X, Z)$, Fubini's theorem gives $𝔼[\varepsilon \mid X = x, Z = z, u \gt -z'\gamma] = 𝔼[\varepsilon] = 0$, while integrating $\phi'(t) = -t\phi(t)$ gives $𝔼[u \mid u \gt -z'\gamma] = \frac{\int _ {-z'\gamma}^{\infty}t\phi(t)\thinspace dt}{\Phi(z'\gamma)} = \frac{\phi(-z'\gamma)}{\Phi(z'\gamma)} = \lambda(z'\gamma)$ (`hansen_2022_probabilitystatistics :: Theorem 5.8`), proving $𝔼[Y \mid X = x, Z = z, S = 1] = x'\beta + \sigma _ {21}\lambda(z'\gamma) = x'\beta + \rho\sigma\lambda(z'\gamma)$ (Heckman (1979)). Moreover, because $\varepsilon \perp u$ and $\mathop{\mathrm{var}}\nolimits[u \mid u \gt -z'\gamma] = 1 - (z'\gamma)\lambda(z'\gamma) - \lambda(z'\gamma)^{2} = 1 + \lambda'(z'\gamma)$ (`hansen_2022_probabilitystatistics :: Theorem 5.8`), the selected-sample error $\eta := Y - X'\beta - \sigma _ {21}\lambda(Z'\gamma)$ has $𝔼[\eta \mid X, Z, S = 1] = 0$ and conditional variance $\mathop{\mathrm{var}}\nolimits[\eta \mid X, Z, S = 1] = (\sigma^{2} - \sigma _ {21}^{2}) + \sigma _ {21}^{2}(1 + \lambda'(Z'\gamma)) = \sigma^{2} + \sigma _ {21}^{2}\lambda'(Z'\gamma) = \sigma^{2}\bigl[1 - \rho^{2}\lambda(Z'\gamma)(Z'\gamma + \lambda(Z'\gamma))\bigr]$, which is inherently heteroskedastic whenever $\sigma _ {21} \ne 0$ and $Z'\gamma$ varies.

**Note.** The text states that (27.7) follows from the same calculation as (27.6) in Result (27.9 sample selection CEF under normal selection error); Exercise 27.8 also asks the reader to show (27.7). Section 27.10 Heckman's Model. Source passage: Ch_27/Ch_27.md, lines 413-419; manuscript p. 864.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Heckman, James (1979): “Sample selection bias as a specification error,” *Econometrica*, 47, 153-161. · [DOI 10.2307/1912352](https://doi.org/10.2307/1912352)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch27/NormalCensoringAndSelection.lean#L436-L465)

---

### Procedure (27.10 Heckman two-step estimator)

**Depends on:** Definition (27.3 inverse Mills ratio), Definition (27.10 Heckman sample selection model), Result (27.10 selected sample CEF in Heckman model)

**Statement.**
Heckman proposed a two-step estimator of the coefficients.

The steps are as follows.

1. Construct (if necessary) the binary variable $S$ from the observed series $Y$.
2. Estimate the coefficient $\widehat{\gamma}$ by probit regression of $S$ on $Z$.
3. Construct the variables $\widehat{\lambda} _ {i}=\lambda\left(Z _ {i}^{\prime} \widehat{\gamma}\right)$.
4. Estimate the coefficients $\left(\widehat{\beta}, \widehat{\sigma} _ {21}\right)$ by least-squares regression of $Y _ {i}$ on $\left(X _ {i}, \widehat{\lambda} _ {i}\right)$ using the sub-sample with $S _ {i}=1$.

**Proof.**
The insight is that the coefficient $\gamma$ is identified by the probit regression of $S$ on $Z$. Given $\gamma$ the coefficients $\beta$ and $\sigma _ {21}$ are identified by least squares regression of $Y$ on $\left(X, \lambda\left(Z^{\prime} \gamma\right)\right)$ using the selected sample.

**Note (addendum).** Mathematical completion (exclusion-restriction identification and two-step generated-regressor covariance): (1) *Identification*: Step 2 identifies $\gamma _ {0}$ from the full-sample probit model under $𝔼[ZZ'] \gt 0$ (assuming no sample separation), and Step 4 identifies $\theta _ {0} := (\beta _ {0}', \sigma _ {21,0})'$ iff the augmented regressor $W := (X', \lambda(Z'\gamma _ {0}))'$ satisfies $𝔼[SWW'] = 𝔼[\Phi(Z'\gamma _ {0})WW'] \gt 0$. When $Z = X$ (no exclusion restriction) and all non-intercept slopes of $\gamma _ {0}$ vanish, $\lambda(Z'\gamma _ {0})$ is constant and strictly collinear with the intercept in $X$, so $(\beta _ {0}, \sigma _ {21,0})$ is unidentified; when $Z = X$ with continuous variation in $X'\gamma _ {0}$, strict convexity $\lambda'' \gt 0$ (`hansen_2022_probabilitystatistics :: Theorem 5.7`) yields fragile parametric identification solely off functional-form curvature of $\lambda(\cdot)$ (suffering severe near-collinearity over ranges where $\lambda$ is nearly linear), whereas partitioning $Z = (X _ {1}', Z _ {2}')'$ with at least one excluded instrument $Z _ {2}$ ($\gamma _ {0,2} \ne 0$ and $\mathop{\mathrm{var}}\nolimits(Z _ {2} \mid X)$ nonsingular) secures robust variation in $\lambda(Z'\gamma _ {0})$ conditional on $X$. (2) *Generated-regressor asymptotic variance*: Stacking the Step-2 probit score $m _ {i}(\gamma) := \frac{\phi(Z _ {i}'\gamma)}{\Phi(Z _ {i}'\gamma)(1 - \Phi(Z _ {i}'\gamma))}Z _ {i}(S _ {i} - \Phi(Z _ {i}'\gamma))$ and Step-4 OLS normal equation $g _ {i}(\theta, \gamma) := S _ {i}\binom{X _ {i}}{\lambda(Z _ {i}'\gamma)}(Y _ {i} - X _ {i}'\beta - \sigma _ {21}\lambda(Z _ {i}'\gamma))$ as a joint GMM system (Newey and McFadden (1994, Theorem 6.1); compare `Theorem 12.9`) with $\eta _ {i} := Y _ {i} - W _ {i}'\theta _ {0}$ and $𝔼[\eta _ {i} \mid X _ {i}, Z _ {i}, S _ {i} = 1] = 0$ gives $G _ {\theta} = 𝔼[\nabla _ {\theta}g _ {i}] = -𝔼[S _ {i}W _ {i}W _ {i}'] \lt 0$, $G _ {\gamma} = 𝔼[\nabla _ {\gamma}g _ {i}] = -\sigma _ {21,0}𝔼[S _ {i}\lambda'(Z _ {i}'\gamma _ {0})W _ {i}Z _ {i}']$, probit information $-M = -𝔼[\nabla _ {\gamma}m _ {i}] = 𝔼\bigl[\frac{\phi(Z _ {i}'\gamma _ {0})^{2}}{\Phi(Z _ {i}'\gamma _ {0})(1 - \Phi(Z _ {i}'\gamma _ {0}))}Z _ {i}Z _ {i}'\bigr] =: V _ {\gamma}^{-1} \gt 0$, and exact cross-moment orthogonality $𝔼[g _ {i}(\theta _ {0}, \gamma _ {0})m _ {i}(\gamma _ {0})'] = 𝔼[S _ {i}W _ {i}𝔼[\eta _ {i} \mid X _ {i}, Z _ {i}, S _ {i} = 1]m _ {i}(\gamma _ {0})'] = 0$. Hence under i.i.d. sampling and $𝔼(\Vert X\Vert^{4} + \Vert Z\Vert^{4}) \lt \infty$, $\sqrt{n}(\widehat{\theta} - \theta _ {0}) \xrightarrow{d} \mathrm{N}(0, V _ {\theta})$ with $V _ {\theta} = G _ {\theta}^{-1}𝔼[S _ {i}\eta _ {i}^{2}W _ {i}W _ {i}']G _ {\theta}^{-1} + G _ {\theta}^{-1}G _ {\gamma}V _ {\gamma}G _ {\gamma}'G _ {\theta}^{-1}$ (Heckman (1979)). Whenever $\sigma _ {21,0} \ne 0$ (${\rho \ne 0}$), conventional Step-4 OLS SEs are inconsistent both because $\mathop{\mathrm{var}}\nolimits(\eta _ {i} \mid X _ {i}, Z _ {i}, S _ {i} = 1) = \sigma^{2} + \sigma _ {21,0}^{2}\lambda'(Z _ {i}'\gamma _ {0})$ is heteroskedastic and because even heteroskedasticity-robust Step-4 OLS SEs omit the positive semidefinite first-step term $G _ {\theta}^{-1}G _ {\gamma}V _ {\gamma}G _ {\gamma}'G _ {\theta}^{-1} \ge 0$, systematically understating true SEs; under $ℍ _ {0} : \sigma _ {21,0} = 0$, both $\mathop{\mathrm{var}}\nolimits(\eta _ {i} \mid X _ {i}, Z _ {i}, S _ {i} = 1) = \sigma^{2}$ and $G _ {\gamma} = 0$, so the conventional Step-4 $t$-statistic on $\widehat{\sigma} _ {21}$ is asymptotically $\mathrm{N}(0, 1)$ (Newey and McFadden (1994, Theorem 6.2)).

**Note.** The identification justification sits immediately before the numbered steps in Section 27.10. Also called Heckit. Because $\widehat{\lambda} _ i = \lambda(Z _ i'\widehat{\gamma})$ is a generated regressor, conventional least-squares covariance matrix estimators from step 4 require adjustment, although the null hypothesis of exogenous selection ($\sigma _ {21} = 0$) can be tested directly using the t-statistic for $\widehat{\sigma} _ {21}$. Section 27.10 Heckman's Model. Source passage: Ch_27/Ch_27.md, lines 421-421, 423-428; proof lines 422-422; manuscript p. 864.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Heckman, James (1979): “Sample selection bias as a specification error,” *Econometrica*, 47, 153-161. · [DOI 10.2307/1912352](https://doi.org/10.2307/1912352) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)

---

### Definition (27.10 Heckman maximum likelihood estimator)

**Depends on:** Definition (27.10 Heckman sample selection model)

**Statement.**
The joint density of $S$ and $Y$ is

$$
    f(s, y \mid x, z)=ℙ[S=0 \mid x, z]^{1-s} f(y, S=1 \mid x, z)^{s} .
$$

The selection probability is $ℙ[S=0 \mid x, z]=1-\Phi\left(z^{\prime} \gamma\right)$. The conditional density component is

$$
    \begin{aligned}
    f(y, S=1, \mid x, z) & =\int _ {0}^{\infty} f\left(y, s^{\ast} \mid x, z\right) d s^{\ast} \cr
    & =\int _ {0}^{\infty} f\left(s^{\ast} \mid y, x, z\right) f(y \mid x, z) d s^{\ast} \cr
    & =\left(1-F\left(s^{\ast} \mid y, x, z\right)\right) f(y \mid x, z) .
    \end{aligned}
$$

The first equality holds because $S=1$ is the same as $S^{\ast}\gt0$. The second factors the joint density into the product of the conditional of $S^{\ast}$ given $Y$ and the marginal of $Y$. The marginal density of $Y$ is $\sigma^{-1} \phi\left(\left(y-x^{\prime} \beta\right) / \sigma\right)$. The conditional distribution of $S^{\ast}$ given $Y$ is $\mathrm{N}\left(Z^{\prime} \gamma+\frac{\sigma _ {21}}{\sigma^{2}}\left(Y-X^{\prime} \beta\right), 1-\frac{\sigma _ {21}}{\sigma^{2}}\right)$. Making these substitutions we obtain the joint mixed density

$$
    f(s, y \mid x, z)=\left(1-\Phi\left(z^{\prime} \gamma\right)\right)^{1-s}\left[\Phi\left(\frac{z^{\prime} \gamma+\frac{\sigma _ {21}}{\sigma^{2}}\left(y-x^{\prime} \beta\right)}{\sqrt{1-\frac{\sigma _ {21}}{\sigma^{2}}}}\right) \frac{1}{\sigma} \phi\left(\frac{y-x^{\prime} \beta}{\sigma}\right)\right]^{s} .
$$

Evaluated at the observations we obtain the log-likelihood function

$$
    \ell _ {n}\left(\beta, \gamma, \sigma^{2}, \sigma _ {21}\right)=\sum _ {S _ {i}=0} \log \left(1-\Phi\left(Z _ {i}^{\prime} \gamma\right)\right)+\sum _ {S _ {i}=1}\left[\log \Phi\left(\frac{Z _ {i}^{\prime} \gamma+\frac{\sigma _ {21}}{\sigma^{2}}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)}{\sqrt{1-\frac{\sigma _ {21}}{\sigma^{2}}}}\right)-\frac{1}{2} \log \left(2 \pi \sigma^{2}\right)-\frac{1}{2 \sigma^{2}}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2}\right] .
$$

The maximum likelihood estimator $\left(\widehat{\beta}, \widehat{\gamma}, \widehat{\sigma}^{2}, \widehat{\sigma} _ {21}\right)$ maximizes the log-likelihood.

**Note (printed slip).** In the conditional density display, the first line prints $\text{'}f(y, S=1, \mid x, z)$' with a stray comma before $\text{'}\mid$', and the third line prints $\text{'}(1 - F(s^{\ast} \mid y, x, z)) f(y \mid x, z)$' after integrating over $s^{\ast} \in (0, \infty)$; read $\text{'}f(y, S=1 \mid x, z)$' and $\text{'}(1 - F(0 \mid y, x, z)) f(y \mid x, z)$'.

**Note (printed slip).** In the conditional distribution of $S^{\ast}$ given $Y$, the joint mixed density, and the log-likelihood $\ell _ n(\beta, \gamma, \sigma^2, \sigma _ {21})$, the conditional variance is printed three times as $\text{'}1 - \frac{\sigma _ {21}}{\sigma^2}$' (and its square root as $\text{'}\sqrt{1 - \frac{\sigma _ {21}}{\sigma^2}}$'); read $\text{'}1 - \frac{\sigma _ {21}^2}{\sigma^2}$' (and $\text{'}\sqrt{1 - \frac{\sigma _ {21}^2}{\sigma^2}}$'), since $\mathop{\mathrm{var}}\nolimits(u \mid e) = 1 - \sigma _ {21}^2/\sigma^2$.

**Note (addendum).** Mathematical completion: Viewing $(S, Y)$ on the disjoint-union measurable space $\lbrace0\rbrace \sqcup (\lbrace1\rbrace \times ℝ)$ with $\sigma$-finite dominating measure $\mu := \delta _ {(0)} \oplus \lambda _ {\lbrace1\rbrace \times ℝ}$, the corrected density and log-likelihood (replacing the printed slip $1 - \sigma _ {21}/\sigma^{2}$ by $1 - \sigma _ {21}^{2}/\sigma^{2}$) are well-defined on the open parameter domain $(\beta, \gamma, \sigma^{2}, \sigma _ {21}) \in ℝ^{k} \times ℝ^{\ell} \times \lbrace(\sigma^{2}, \sigma _ {21}) \in (0, \infty) \times ℝ : \sigma _ {21}^{2} \lt \sigma^{2}\rbrace$ (equivalently ${\sigma \gt 0}$ and $\rho := \sigma _ {21}/\sigma \in (-1, 1)$, so $\Sigma _ {eu} \gt 0$ and $\sqrt{1 - \rho^{2}} \gt 0$). By `hansen_2022_probabilitystatistics :: Theorem 5.16`, conditional on $(X, Z) = (x, z)$ and $Y^{\ast} = y$ ($e = y - x'\beta$), $S^{\ast} \mid (Y^{\ast} = y, x, z) \sim \mathrm{N}\bigl(z'\gamma + \frac{\sigma _ {21}}{\sigma^{2}}(y - x'\beta),\thinspace 1 - \frac{\sigma _ {21}^{2}}{\sigma^{2}}\bigr)$, whence $1 - F _ {S^{\ast} \mid Y^{\ast}}(0 \mid y, x, z) = 1 - \Phi\bigl(\frac{-z'\gamma - (\sigma _ {21}/\sigma^{2})(y - x'\beta)}{\sqrt{1 - \sigma _ {21}^{2}/\sigma^{2}}}\bigr) = \Phi\bigl(\frac{z'\gamma + (\sigma _ {21}/\sigma^{2})(y - x'\beta)}{\sqrt{1 - \sigma _ {21}^{2}/\sigma^{2}}}\bigr)$ (`hansen_2022_probabilitystatistics :: Result (5.2 standard normal symmetry)`), and integrating over $y \in ℝ$ recovers $ℙ[S = 1 \mid x, z] = \Phi(z'\gamma)$, so $\int f(s, y \mid x, z)\thinspace d\mu = 1$. Unlike Type-1 Tobit (`Result (27.5 Olsen global concavity of reparameterized Tobit log-likelihood)`), the Heckman log-likelihood is not globally concave (even under unconstrained $(\log\sigma, \mathop{\mathrm{atanh}}\nolimits\rho) \in ℝ^{2}$ reparameterization) and may exhibit multiple local maxima (Olsen (1982); Nawata (1994)), motivating initialization at consistent two-step estimates (`Procedure (27.10 Heckman two-step estimator)`); under correct bivariate-normal specification and identification, the global MLE achieves the Cramér–Rao asymptotic variance bound.

**Note.** Section 27.10 Heckman's Model. Source passage: Ch_27/Ch_27.md, lines 435-463; manuscript p. 864-865.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Nawata, Kazumitsu (1994): “Estimation of sample selection bias models by the maximum likelihood estimator and Heckman's two-step estimator,” *Economics Letters*, 45, 33-40. · [DOI 10.1016/0165-1765(94)90053-1](https://doi.org/10.1016/0165-1765%2894%2990053-1) (3) Olsen, Randall J. (1982): “Distributional tests for selectivity bias and a more robust likelihood estimator,” *International Economic Review*, 23, 223-240. · [DOI 10.2307/2526473](https://doi.org/10.2307/2526473)

---

### Definition (27.11 nonparametric selection model and propensity score)

**Depends on:** none

**Statement.**
A nonparametric selection model is

$$
    \begin{aligned}
    Y^{\ast} & =m(X)+e \cr
    S^{\ast} & =g(Z)+u \cr
    S & =\mathbb{1}\left\lbrace S^{\ast}\gt0\right\rbrace \cr
    Y & =\left\lbrace\begin{array}{cl}
    Y^{\ast} & \text { if } S=1 \cr
    \text { missing } & \text { if } S=0
    \end{array}\right.
    \end{aligned}
$$

where the distribution of $(e, u)$ is unknown. For simplicity we assume that $(e, u)$ are independent of $(X, Z)$.

Selection occurs if $u\gt-g(Z)$. This is unaffected by monotonically increasing transformations. Therefore the distribution of $u$ is not separately identified from the function $g(Z)$. Consequently we can normalize the distribution of $u$ to a convenient form. Here we use the normal distribution: $u \sim \Phi(x)$.

Since the functions $m(X)$ and $g(Z)$ are nonparametric we can use series methods to approximate them by linear models of the form $m(X)=X^{\prime} \beta$ and $g(Z)=Z^{\prime} \gamma$ after suitable variable transformation. We will use this latter notation to link the models to estimation methods.

The conditional probability of selection is

$$
    p(Z)=ℙ[S=1 \mid Z]=ℙ\left[u\gt-Z^{\prime} \gamma \mid Z\right]=\Phi\left(Z^{\prime} \gamma\right) .
$$

The probability $p(Z)$ is known as the **propensity score**; it is nonparametrically identified from the joint distribution of $(S, Z)$, so the function $g(Z)=Z^{\prime} \gamma$ is identified. The coefficient $\gamma$ and propensity score can be estimated by binary choice methods, for example by a series probit regression.

**Note (addendum).** Mathematical completion: Normalizing $u \sim \mathrm{N}(0, 1)$ in $S = \mathbb{1}\lbrace\tilde{g}(Z) + \tilde{u} \gt 0\rbrace$ with $(\tilde{e}, \tilde{u}) \perp (X, Z)$ is without loss of generality if the raw selection error $\tilde{u}$ has a continuous, strictly increasing CDF $F _ {\tilde{u}} : ℝ \to (0, 1)$ and $0 \lt p(z) = ℙ[S = 1 \mid Z = z] \lt 1$ for all $z$: then $F _ {-\tilde{u}}(t) = 1 - F _ {\tilde{u}}(-t) \in (0, 1)$ is continuous and strictly increasing, and the monotone transformation $u := -\Phi^{-1}(F _ {-\tilde{u}}(-\tilde{u})) \sim \mathrm{N}(0, 1)$ satisfies $(e, u) \perp (X, Z)$ and $\lbrace\tilde{u} \gt -\tilde{g}(Z)\rbrace = \lbrace u \gt -g(Z)\rbrace$ a.s. with finite $g(z) := \Phi^{-1}(p(z)) \in ℝ$ (`hansen_2022_probabilitystatistics :: Definition (5.2 standard normal distribution function)`), whereas boundary probabilities $p(z) \in \lbrace0, 1\rbrace$ would send $\Phi^{-1}(p(z))$ to $\pm\infty$. Independence $(e, u) \perp (X, Z)$ also implies the index-sufficiency identity $ℙ[S = 1 \mid X, Z] = ℙ[u \gt -g(Z) \mid X, Z] = \Phi(g(Z)) = ℙ[S = 1 \mid Z] = p(Z)$ (so $Z$ must include every outcome covariate in $X$ that influences selection), and replacing $(m(X), g(Z))$ by $(X'\beta, Z'\gamma)$ represents $\text{finite-}K _ {n}$ series approximations whose approximation bias vanishes asymptotically as $K _ {n} \to \infty$ (Das, Newey, and Vella (2003)).

**Note.** Section 27.11 Nonparametric Selection. Source passage: Ch_27/Ch_27.md, lines 471-497; manuscript p. 865.

**Note (references).** (1) Das, Mitali, Whitney K. Newey, and Francis Vella (2003): “Nonparametric estimation of sample selection models,” *The Review of Economic Studies*, 70, 33-58. · [DOI 10.1111/1467-937x.00236](https://doi.org/10.1111/1467-937x.00236) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Result (27.11 control function representations of nonparametric selection CEF)

**Depends on:** Definition (27.3 inverse Mills ratio), Definition (27.11 nonparametric selection model and propensity score)

**Regime.** nonparametric selection model Y* = m(X) + e, S = 1{g(Z) + u > 0} with series representations m(X) = X'beta and g(Z) = Z'gamma, (e, u) independent of (X, Z), and normalized u ~ N(0, 1)

**Delivers.** three equivalent control-function representations of E[Y &#124; X, Z, S = 1] in terms of Z'gamma, the propensity score p(Z), and the inverse Mills ratio lambda(Z'gamma)

**Statement.**
The CEF of $Y$ given selection is

$$
    𝔼[Y \mid X, Z, S=1]=X^{\prime} \beta+h _ {1}\left(Z^{\prime} \gamma\right) \qquad (27.8)
$$

where $h _ {1}(x)=𝔼[e \mid u\gt-x]$.

There are two alternative representations of the CEF which are potentially useful.

$$
    𝔼[Y \mid X, Z, S=1]=X^{\prime} \beta+h _ {2}\bigl(p(Z))\bigr) \qquad (27.9)
$$

where $h _ {2}(x)=h _ {1}\left(\Phi^{-1}(x)\right)$.

$$
    𝔼[Y \mid X, Z, S=1]=X^{\prime} \beta+h _ {3}\left(\lambda\left(Z^{\prime} \gamma\right)\right) \qquad (27.10)
$$

where $h _ {3}(x)=h _ {1}\left(\lambda^{-1}(x)\right)$.

**Proof.**
Since $g(Z)=\Phi^{-1}(p(Z))$ we have the representation

$$
    𝔼[Y \mid X, Z, S=1]=X^{\prime} \beta+h _ {2}\bigl(p(Z))\bigr) \qquad (27.9)
$$

where $h _ {2}(x)=h _ {1}\left(\Phi^{-1}(x)\right)$.
Also, because $\lambda(x)$ is invertible we have the representation

$$
    𝔼[Y \mid X, Z, S=1]=X^{\prime} \beta+h _ {3}\left(\lambda\left(Z^{\prime} \gamma\right)\right) \qquad (27.10)
$$

where $h _ {3}(x)=h _ {1}\left(\lambda^{-1}(x)\right)$.

**Note (addendum).** Mathematical completion: (1) *Hypotheses and smooth reparameterizations*: Assume $𝔼\vert e\vert \lt \infty$, $(e, u) \perp (X, Z)$, and $u \sim \mathrm{N}(0, 1)$ (so $ℙ[u \gt -x] = \Phi(x) \in (0, 1)$ for all $x \in ℝ$ and $p(Z) = \Phi(g(Z)) \in (0, 1){}$). Disintegrating on $(X, Z) = (x _ {0}, z _ {0})$ via independence gives $𝔼[Y \mid X = x _ {0}, Z = z _ {0}, S = 1] = m(x _ {0}) + \Phi(g(z _ {0}))^{-1}𝔼[e\mathbb{1}\lbrace u \gt -g(z _ {0})\rbrace] = m(x _ {0}) + h _ {1}(g(z _ {0}))$ with $\vert h _ {1}(x)\vert \le \Phi(x)^{-1}𝔼\vert e\vert \lt \infty$. In (27.9) (where $h _ {2}\bigl(p(Z))\bigr)$ carries a stray closing parenthesis; read $h _ {2}(p(Z)){}$), $\Phi : ℝ \to (0, 1)$ is a smooth strictly increasing bijection with inverse $\Phi^{-1} : (0, 1) \to ℝ$. In (27.10), invertibility of $\lambda : ℝ \to (0, \infty)$ follows from `hansen_2022_probabilitystatistics :: Theorem 5.7`: $\lambda \in C^{\infty}(ℝ)$ satisfies $\lambda'(x) = -\lambda(x)(x + \lambda(x)) \lt 0$ everywhere (hence is strictly decreasing and injective), $\lim _ {x \to +\infty}\lambda(x) = 0$, and $\lambda(x) \gt -x \to +\infty$ as $x \to -\infty$ (since $x + \lambda(x) \gt 0$), so by the Intermediate Value and Inverse Function Theorems $\lambda(ℝ) = (0, \infty)$ and $\lambda^{-1} : (0, \infty) \to ℝ$ is smooth, making $h _ {3} = h _ {1} \circ \lambda^{-1} : (0, \infty) \to ℝ$ well-defined (and exact linear $h _ {3}(v) = \sigma _ {21}v$ under joint normality). (2) *Additive-constant non-identification and exclusion restriction*: In $𝔼[Y \mid X, Z, S = 1] = m(X) + h _ {2}(p(Z))$, for every constant $c \in ℝ$ the shifted pair $(m(X) + c,\thinspace h _ {2}(p(Z)) - c)$ produces the identical selected-sample CEF. Separate nonparametric identification of $m(\cdot)$ up to an additive constant requires an exclusion restriction in $Z$ such that $ℙ[l(X) + b(p(Z)) = 0 \mid S = 1] = 1 \implies l(X)$ is a.s. constant (Das, Newey, and Vella (2003, Theorem 2.1); when $Z = X$, setting $l(X) = -h _ {2}(p(X))$ destroys identification completely), while identifying the intercept under $𝔼[e] = 0$ additionally requires identification at infinity, $\mathop{\mathrm{ess\thinspace sup}}\nolimits p(Z) = 1$, so $\lim _ {p \uparrow 1} h _ {2}(p) = 𝔼[e] = 0$ (Heckman (1990); Andrews and Schafgans (1998)).

**Note.** Equation (27.8) follows directly by conditioning on $S = \mathbb{1}\lbrace Z'\gamma + u \gt 0\rbrace = 1$ under independence of $(e, u)$ from $(X, Z)$, and the reparameterizations (27.9) and (27.10) are derived inline. Equations (27.8)-(27.10) motivate two-step series estimators that regress $Y$ on $X$ and a low-order series expansion in $Z'\widehat{\gamma}$, $\widehat{p} = \Phi(Z'\widehat{\gamma})$, or $\widehat{\lambda} = \lambda(Z'\widehat{\gamma})$ using a first-step binary choice estimator $\widehat{\gamma}$, with GMM or two-step bootstrap inference to account for the generated regressor. Section 27.11 Nonparametric Selection. Source passage: Ch_27/Ch_27.md, lines 499-505, 507-507, 510-514, 517-521; proof lines 508-521; manuscript p. 865-866.

**Note (references).** (1) Andrews, Donald W. K. and Marcia M. A. Schafgans (1998): “Semiparametric estimation of the intercept of a sample selection model,” *Review of Economic Studies*, 65, 497-517. · [DOI 10.1111/1467-937x.00055](https://doi.org/10.1111/1467-937x.00055) (2) Das, Mitali, Whitney K. Newey, and Francis Vella (2003): “Nonparametric estimation of sample selection models,” *The Review of Economic Studies*, 70, 33-58. · [DOI 10.1111/1467-937x.00236](https://doi.org/10.1111/1467-937x.00236) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (4) Heckman, James J. (1990): “Varieties of selection bias,” *American Economic Review*, 80, 313-318. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch27/NormalCensoringAndSelection.lean#L511-L541). Also: [`result_27_11_control_function_representations_nonparametric_normal`](../../../lean/Hansen_METRICS/Ch27/NormalCensoringAndSelection.lean#L575-L612)

---

### Definition (27.12 panel Tobit model)

**Depends on:** Definition (27.2 Tobit regression model)

**Statement.**
A panel censored regression (panel Tobit) equation is

$$
    \begin{aligned}
    & Y _ {i t}^{\ast}=X _ {i t}^{\prime} \beta+u _ {i}+e _ {i t} \cr
    & Y _ {i t}=\max \left(Y _ {i t}^{\ast}, 0\right) .
    \end{aligned}
$$

The individual effect $u _ {i}$ can be treated as a random effect (uncorrelated with the errors) or a fixed effect (unstructured correlation).

**Note (printed slip).** The text prints 'treated as a random effect (uncorrelated with the errors) or a fixed effect (unstructured correlation)'; read 'uncorrelated with the regressors' (the idiosyncratic errors are assumed independent of the regressors and $u _ i$ in both specifications).

**Note (addendum).** Mathematical completion: In nonlinear panel Tobit with fixed $T$ as $n \to \infty$, treating $(u _ {1}, \dots, u _ {n})$ as free parameters in joint MLE is inconsistent due to the Neyman and Scott (1948) incidental-parameters problem, and standard within-differencing fails because $\max(X _ {i2}'\beta + u _ {i} + e _ {i2}, 0) - \max(X _ {i1}'\beta + u _ {i} + e _ {i1}, 0)$ does not eliminate $u _ {i}$. To make Honoré's (1992) $T = 2$ fixed-effects symmetry argument exact (relaxing independence to conditional exchangeability $(e _ {i1}, e _ {i2}) \stackrel{d}{=} (e _ {i2}, e _ {i1})$ given $(X _ {i1}, X _ {i2}, u _ {i})$ with arbitrary correlation between $u _ {i}$ and $(X _ {i1}, X _ {i2}){}$), set $\Delta X _ {i} := X _ {i1} - X _ {i2}$ and $c _ {i} := -\min(X _ {i1}'\beta _ {0}, X _ {i2}'\beta _ {0}) - u _ {i}$. Direct case inspection of $Y _ {it} = \max(X _ {it}'\beta _ {0} + u _ {i} + e _ {it}, 0) \ge 0$ gives the exact event identities $\lbrace Y _ {i1} - Y _ {i2} \gt \Delta X _ {i}'\beta _ {0},\thinspace Y _ {i1} \gt 0\rbrace = \lbrace e _ {i1} \gt \max(e _ {i2}, c _ {i})\rbrace$ and $\lbrace Y _ {i1} - Y _ {i2} \lt \Delta X _ {i}'\beta _ {0},\thinspace Y _ {i2} \gt 0\rbrace = \lbrace e _ {i2} \gt \max(e _ {i1}, c _ {i})\rbrace$, which swap under $(e _ {i1}, e _ {i2}) \leftrightarrow (e _ {i2}, e _ {i1})$. Consequently, the $u _ {i}$-free trimmed LAD score $\psi _ {\mathrm{Hon}}(Y _ {i1}, Y _ {i2}, d) := \mathbb{1}\lbrace Y _ {i1} - Y _ {i2} \gt d,\thinspace Y _ {i1} \gt 0\rbrace - \mathbb{1}\lbrace Y _ {i1} - Y _ {i2} \lt d,\thinspace Y _ {i2} \gt 0\rbrace$ satisfies $𝔼[\psi _ {\mathrm{Hon}}(Y _ {i1}, Y _ {i2}, \Delta X _ {i}'\beta _ {0}) \mid X _ {i1}, X _ {i2}, u _ {i}] = 0$ and hence $𝔼[\Delta X _ {i}\thinspace\psi _ {\mathrm{Hon}}(Y _ {i1}, Y _ {i2}, \Delta X _ {i}'\beta _ {0})] = 0$, identifying $\beta _ {0}$ on time-varying regressors under full-rank variation of $\Delta X _ {i}$ on the doubly uncensored region (Honoré (1992, Theorem 1)).

**Note.** Under joint normality a random effects MLE is available (`xttobit` in Stata), while Honoré (1992) derives GMM moment conditions for the fixed effects panel Tobit model (`Pantob`). Section 27.12 Panel Data. Source passage: Ch_27/Ch_27.md, lines 541-550; manuscript p. 866.

**Note (references).** (1) Honoré, Bo E. (1992): “Trimmed LAD and least squares estimation of truncated and censored regression models with fixed effects,” *Econometrica*, 60, 533-565. · [DOI 10.2307/2951583](https://doi.org/10.2307/2951583) (2) Neyman, Jerzy and Elizabeth L. Scott (1948): “Consistent estimates based on partially consistent observations,” *Econometrica*, 16, 1-32. · [DOI 10.2307/1914288](https://doi.org/10.2307/1914288)

---

### Definition (27.12 panel sample selection model)

**Depends on:** Definition (27.10 Heckman sample selection model)

**Statement.**
A panel sample selection model is

$$
    \begin{aligned}
    & Y _ {i t}^{\ast}=X _ {i t}^{\prime} \beta+u _ {i}+e _ {i t} \cr
    & S _ {i t}^{\ast}=Z _ {i t}^{\prime} \gamma+\eta _ {i}+v _ {i t} \cr
    & S _ {i t}=\mathbb{1}\left\lbrace S _ {i t}^{\ast}\gt0\right\rbrace \cr
    & Y _ {i t}=\left\lbrace\begin{array}{cc}
    Y _ {i t}^{\ast} & \text { if } S _ {i t}=1 \cr
    \text { missing } & \text { if } S _ {i t}=0
    \end{array} .\right.
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: To make Kyriazidou's (1997) $T = 2$ selection-cancellation principle exact while allowing $(u _ {i}, \eta _ {i})$ to depend arbitrarily on $W _ {i} := (X _ {i1}, X _ {i2}, Z _ {i1}, Z _ {i2})$, assume conditional time-exchangeability $(e _ {i1}, v _ {i1}, e _ {i2}, v _ {i2}) \stackrel{d}{=} (e _ {i2}, v _ {i2}, e _ {i1}, v _ {i1})$ given $(W _ {i}, u _ {i}, \eta _ {i})$ with $𝔼\vert e _ {it}\vert \lt \infty$. On $\lbrace S _ {i1} = S _ {i2} = 1\rbrace = \lbrace v _ {i1} \gt -Z _ {i1}'\gamma _ {0} - \eta _ {i},\thinspace v _ {i2} \gt -Z _ {i2}'\gamma _ {0} - \eta _ {i}\rbrace$, first-differencing removes $u _ {i}$ to give $\Delta Y _ {i} := Y _ {i1} - Y _ {i2} = \Delta X _ {i}'\beta _ {0} + (e _ {i1} - e _ {i2})$, so $𝔼[\Delta Y _ {i} \mid W _ {i}, u _ {i}, \eta _ {i}, S _ {i1} = S _ {i2} = 1] = \Delta X _ {i}'\beta _ {0} + \Lambda _ {1}(Z _ {i1}'\gamma _ {0} + \eta _ {i}, Z _ {i2}'\gamma _ {0} + \eta _ {i}; W _ {i}, u _ {i}, \eta _ {i}) - \Lambda _ {2}(Z _ {i1}'\gamma _ {0} + \eta _ {i}, Z _ {i2}'\gamma _ {0} + \eta _ {i}; W _ {i}, u _ {i}, \eta _ {i})$ where $\Lambda _ {t}(a _ {1}, a _ {2}; \cdot) := 𝔼[e _ {it} \mid \cdot, v _ {i1} \gt -a _ {1}, v _ {i2} \gt -a _ {2}]$. Conditional exchangeability implies $\Lambda _ {1}(a, a; \cdot) = \Lambda _ {2}(a, a; \cdot)$ for every $a \in ℝ$, so whenever $\Delta Z _ {i}'\gamma _ {0} := (Z _ {i1} - Z _ {i2})'\gamma _ {0} = 0$, both arguments equal $Z _ {i1}'\gamma _ {0} + \eta _ {i}$ and the selection bias cancels identically regardless of $\eta _ {i}$. Because $\lbrace\Delta Z _ {i}'\gamma _ {0} = 0\rbrace$ has probability zero for continuous $\Delta Z _ {i}'\gamma _ {0}$, kernel-weighted least squares with weights $h _ {n}^{-1}K(\Delta Z _ {i}'\widehat{\gamma}/h _ {n})$ ($h _ {n} \to 0$, $nh _ {n} \to \infty$, using a $\sqrt{n}$-consistent scale-normalized first-step estimator $\widehat{\gamma}$) converges at the nonparametric one-dimensional kernel rate $\sqrt{nh _ {n}}$ (slower than $\sqrt{n}$) and requires $𝔼[\Delta X _ {i}\Delta X _ {i}' \mid \Delta Z _ {i}'\gamma _ {0} = 0, S _ {i1} = S _ {i2} = 1] \gt 0$, i.e., time-varying variation in $\Delta X _ {i}$ not collinear with $\Delta Z _ {i}'\gamma _ {0}$ (Kyriazidou (1997, Theorem 1)).

**Note.** Kyriazidou (1997) estimates $\gamma$ up to scale from the binary panel selection equation and then estimates $\beta$ by kernel-weighted least squares on observations selected in both periods with weights depending on $(Z _ {i1} - Z _ {i2})'\widehat{\gamma}$. Section 27.12 Panel Data. Source passage: Ch_27/Ch_27.md, lines 556-568; manuscript p. 867.

**Note (references).** (1) Kyriazidou, Ekaterini (1997): “Estimation of a panel data sample selection model,” *Econometrica*, 65, 1335-1364. · [DOI 10.2307/2171739](https://doi.org/10.2307/2171739)

---

[Previous part](part_01.md) · End of [`ch27`](../ch27.md)
