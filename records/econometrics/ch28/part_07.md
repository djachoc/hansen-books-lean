[Econometrics: records](../README.md) / [`ch28`](../ch28.md) / part 7 of 7

### Definition (28.27 AIC weights and Smoothed AIC estimator)

**Depends on:** Definition (28.2 likelihood BIC and AIC), Definition 28.4, Definition (28.26 model averaging estimator and equal weighting)

**Statement.**
Burnham and Anderson (1998) follow a suggestion they credit to Akaike that if we make the same transformation to the AIC as to the BIC to obtain the smoothed BIC weights we obtain frequentist approximate probabilities for the models. Specifically they propose the **AIC weights**

$$
    w _ {m}=\frac{\exp \left(-\mathrm{AIC} _ {m} / 2\right)}{\sum _ {j=1}^{M} \exp \left(-\mathrm{AIC} _ {j} / 2\right)} .
$$

Computationally the AIC weights should be computed using AIC differences. Define

$$
    \begin{aligned}
    \mathrm{AIC}^{\ast} & =\min _ {1 \leq m \leq M} \mathrm{AIC} _ {m} \cr
    \Delta \mathrm{AIC} _ {m} & =\mathrm{AIC} _ {m}-\mathrm{AIC}^{\ast} .
    \end{aligned}
$$

The AIC weights algebraically equal

$$
    w _ {m}=\frac{\exp \left(-\Delta \mathrm{AIC} _ {m} \mathrm{AIC} _ {m} / 2\right)}{\sum _ {j=1}^{M} \exp \left(-\Delta \mathrm{AIC} _ {j} / 2\right)} .
$$

The **Smoothed AIC (SAIC)** estimator is

$$
    \widehat{\theta} _ {\text {saic }}=\sum _ {m=1}^{M} w _ {m} \widehat{\theta} _ {m} .
$$

**Referenced equations:**

$$
    \mathrm{AIC}=-2 \ell _ {n}(\widehat{\theta})+2 K . \qquad (28.7)
$$

$$
    \widehat{\theta}(w)=\sum _ {m=1}^{M} w _ {m} \widehat{\theta} _ {m} . \qquad (28.29)
$$

**Note (printed slip).** In the AIC-difference weight formula, the numerator prints $\exp(-\Delta\mathrm{AIC} _ m\mathrm{AIC} _ m/2)$ with $\mathrm{AIC} _ m$ duplicated; read $\exp(-\Delta\mathrm{AIC} _ m/2)$.

**Note (addendum).** Mathematical completion: With the numerator typo corrected to $\exp(-\Delta\mathrm{AIC} _ {m}/2)$, $\Delta\mathrm{AIC} _ {m} \ge 0$ again guarantees $\sum _ {j=1}^{M}\exp(-\Delta\mathrm{AIC} _ {j}/2) \ge 1$ and $w _ {m} \le e^{-5} \approx 0.006738 \lt 0.01$ whenever $\Delta\mathrm{AIC} _ {m} \ge 10$ (Buckland, Burnham, and Augustin (1997); Hjort and Claeskens (2003, Section 4)). Under the regularity conditions of `Theorem 28.6` and `Theorem 28.7`, for every false model $ℳ _ {m} \notin \overline{ℳ}^{\ast}$ and $ℳ _ {1} \in \overline{ℳ}^{\ast}$, $\mathrm{AIC} _ {m} - \mathrm{AIC} _ {1} \asymp n \xrightarrow{p} +\infty$ implies $w _ {m} \xrightarrow{p} 0$, whereas for nested true models $ℳ _ {1} \subsetneq ℳ _ {j} \in \overline{ℳ}^{\ast}$, $\mathrm{AIC} _ {j} - \mathrm{AIC} _ {1} = 2(K _ {j} - K _ {1}) - \mathrm{LR} _ {j,1} \xrightarrow{d} 2(K _ {j} - K _ {1}) - \chi _ {K _ {j} - K _ {1}}^{2}$ stays $O _ {p}(1)$, so SAIC weights converge jointly in distribution to strictly positive random weights supported on $(0, 1)$ across $\overline{ℳ}^{\ast}$.

**Note.** Defines Burnham-Anderson AIC weights $w _ m=\exp(-\mathrm{AIC} _ m/2)/\sum _ {j=1}^M\exp(-\mathrm{AIC} _ j/2)$, their $\Delta\mathrm{AIC} _ m$ form, and the Smoothed AIC (SAIC) estimator $\widehat{\theta} _ {\text{saic}}$. Section 28.27 Smoothed BIC and AIC. Source passage: Ch_28/Ch_28.md, lines 1336-1340, 1346-1359, 1363-1367; manuscript p. 908.

**Note (references).** (1) Buckland, Steven T., Kenneth P. Burnham, and Nicole H. Augustin (1997): “Model selection: An integral part of inference,” *Biometrics*, 53, 603-618. · [DOI 10.2307/2533961](https://doi.org/10.2307/2533961) (2) Burnham, Kenneth P. and David R. Anderson (1998): *Model Selection and MultiModel Inference: A Practical Information-Theoretic Approach*, Second Edition, Springer. · [1998 edition DOI 10.1007/978-1-4757-2917-7](https://doi.org/10.1007/978-1-4757-2917-7) · [2002 second-edition ISBN 978-0-387-95364-9](https://link.springer.com/book/10.1007/b97636) (3) Hjort, Nils Lid and Gerda Claeskens (2003): “Frequentist model average estimators,” *Journal of the American Statistical Association*, 98, 879-899. · [DOI 10.1198/016214503000000828](https://doi.org/10.1198/016214503000000828)

---

### Definition (28.28 Mallows model averaging estimator)

**Depends on:** Definition (28.6 Mallows criterion), Definition (28.23 restricted James-Stein shrinkage estimator), Definition 28.4, Definition (28.26 model averaging estimator and equal weighting)

**Statement.**
Suppose that there are $M$ models for $m(X)$, each which takes the form $\beta _ {m}^{\prime} X _ {m}$ for some $K _ {m} \times 1$ regression vector $X _ {m}$. The $m^{t h}$ model estimator of the coefficient is $\widehat{\beta} _ {m}=\left(𝑿 _ {m}^{\prime} 𝑿 _ {m}\right)^{-1} 𝑿 _ {m}^{\prime} 𝒀$, and the estimator of the vector $𝒎$ is $\widehat{𝒎} _ {m}=𝑷 _ {m} 𝒀$ where $𝑷 _ {m}=𝑿 _ {m}\left(𝑿 _ {m}^{\prime} 𝑿 _ {m}\right)^{-1} 𝑿 _ {m}^{\prime}$. The corresponding residual vector is $\widehat{𝒆} _ {m}=$ $\left(𝑰 _ {n}-𝑷 _ {m}\right) 𝒀$.

The model averaging estimator for fixed weights is

$$
    \widehat{𝒎} _ {m}(w)=\sum _ {m=1}^{M} w _ {m} 𝑷 _ {m} 𝒀=𝑷(w) 𝒀
$$

where

$$
    𝑷(w)=\sum _ {m=1}^{M} w _ {m} 𝑷 _ {m} .
$$

The model averaging residual is

$$
    \widehat{𝒆}(w)=\left(𝑰 _ {n}-𝑷(w)\right) 𝒀=\sum _ {m=1}^{M} w _ {m}\left(𝑰 _ {n}-𝑷 _ {m}\right) 𝒀 .
$$

The estimator $\widehat{𝒎} _ {m}(w)$ is linear in $𝒀$ so the Mallows criterion can be applied. It equals

$$
    \begin{aligned}
    C(w) & =\widehat{𝒆}(w)^{\prime} \widehat{𝒆}(w)+2 \widetilde{\sigma}^{2} \mathop{\mathrm{tr}}\nolimits(𝑷(w)) \cr
    & =\widehat{𝒆}(w)^{\prime} \widehat{𝒆}(w)+2 \widetilde{\sigma}^{2} \sum _ {m=1}^{M} w _ {m} K _ {m}
    \end{aligned}
$$

where $\widetilde{\sigma}^{2}$ is a preliminary ${ }^{7}$ estimator of $\sigma^{2}$.

The Mallows-selected weight vector is that which minimizes the Mallows criterion. It equals

$$
    \widehat{w} _ {\mathrm{mma}}=\underset{w \in 𝒮}{\mathop{\mathrm{argmin}}\nolimits} C(w) . \qquad (28.30)
$$

Computationally it is useful to observe that $C(w)$ is a quadratric function in $w$. Indeed, by defining the $n \times M$ matrix $\widehat{𝑬}=\left[\widehat{𝒆} _ {1}, \ldots, \widehat{𝒆} _ {M}\right]$ of residual vectors and the $M \times 1$ vector $𝑲=\left[K _ {1}, \ldots, K _ {M}\right]$ the criterion is

$$
    C(w)=w^{\prime} \widehat{𝑬}^{\prime} \widehat{𝑬} w+2 \widetilde{\sigma}^{2} 𝑲^{\prime} w .
$$

The probability simplex $𝒮$ is defined by one equality and ${2} M$ inequality constraints. The minimization problem (28.30) falls in the category of **quadratic programming** which means optimization of a quadratic subject to linear equality and inequality constraints. This is a well-studied area of numerical optimization and numerical solutions are widely available. In R use the command `solve.QP` in the package `quadprog`. In MATLAB use the command `quadprog`.

Once the weights $\widehat{w}$ are obtained the model averaging estimator of the coefficients are found by averaging the model estimates $\widehat{\beta} _ {m}$ using the weights.

In the special case of two nested models the Mallows criterion can be written as

$$
    \begin{aligned}
    C(w) & =(w, 1-w)\left(\begin{array}{cc}
    \widehat{𝒆} _ {1}^{\prime} \widehat{𝒆} _ {1} & \widehat{𝒆} _ {1}^{\prime} \widehat{𝒆} _ {2} \cr
    \widehat{𝒆} _ {2}^{\prime} \widehat{𝒆} _ {1} & \widehat{𝒆} _ {2}^{\prime} \widehat{𝒆} _ {2}
    \end{array}\right)\binom{w}{1-w}+2 \widetilde{\sigma}^{2}\left(w K _ {1}+(1-w) K _ {2}\right) \cr
    & =(w, 1-w)\left(\begin{array}{cc}
    \widehat{𝒆} _ {1}^{\prime} \widehat{𝒆} _ {1} & \widehat{𝒆} _ {2}^{\prime} \widehat{𝒆} _ {2} \cr
    \widehat{𝒆} _ {2}^{\prime} \widehat{𝒆} _ {2} & \widehat{𝒆} _ {2}^{\prime} \widehat{𝒆} _ {2}
    \end{array}\right)\binom{1-w}{w}+2 \widetilde{\sigma}^{2}\left(w K _ {1}+(1-w) K _ {2}\right) \cr
    & =w^{2}\left(\widehat{𝒆} _ {1}^{\prime} \widehat{𝒆} _ {1}-\widehat{𝒆} _ {2}^{\prime} \widehat{𝒆} _ {2}\right)+\widehat{𝒆} _ {2}^{\prime} \widehat{𝒆} _ {2}-2 \widetilde{\sigma}^{2}\left(K _ {2}-K _ {1}\right) w+2 \widetilde{\sigma}^{2}
    \end{aligned}
$$

where we assume $K _ {1}\lt K _ {2}$ so that $\widehat{𝒆} _ {1}^{\prime} \widehat{𝒆} _ {2}=𝒀^{\prime}\left(𝑰 _ {n}-𝑷 _ {1}\right)\left(𝑰 _ {n}-𝑷 _ {2}\right) 𝒀=𝒀^{\prime}\left(𝑰 _ {n}-𝑷 _ {2}\right) 𝒀=\widehat{𝒆} _ {2}^{\prime} \widehat{𝒆} _ {2}$. The minimizer
of this criterion is

$$
    \widehat{w}=\left(\frac{\widetilde{\sigma}^{2}\left(K _ {2}-K _ {1}\right)}{\widehat{𝒆} _ {1}^{\prime} \widehat{𝒆} _ {1}-\widehat{𝒆} _ {2}^{\prime} \widehat{𝒆} _ {2}}\right) _ {1} .
$$

This is the same as the Stein Rule weight (28.27) with a slightly different shrinkage constant. Thus the Mallows averaging estimator for $M=2$ is a Stein Rule estimator. Hence for $M\gt2$ the Mallows averaging estimator is a generalization of the James-Stein estimator to multiple models.

**Referenced equations:**

$$
    C _ {p}=\widehat{𝒆}^{\prime} \widehat{𝒆}+2 \widetilde{\sigma}^{2} \mathop{\mathrm{tr}}\nolimits(𝑨) \qquad (28.14)
$$

$$
    \widetilde{\theta}^{+}=\widehat{\theta}-\left(\frac{q-2}{J}\right) _ {1}\left(\widehat{\theta}-\widehat{\theta} _ {𝑹}\right) \qquad (28.27)
$$

$$
    \widehat{\theta}(w)=\sum _ {m=1}^{M} w _ {m} \widehat{\theta} _ {m} . \qquad (28.29)
$$

**Note (printed slip).** The fixed-weight averaging fit is written $\widehat{𝒎} _ m(w)$ in two places with a stray subscript $m$ even though $m$ is summed over $1,\ldots,M$; read $\widehat{𝒎}(w)$.

**Note (printed slip).** In the three-line Mallows expansion for $M=2$ nested models ($K _ 1\lt K _ 2$), the second line flips the column vector $\binom{w}{1-w}$ to $\binom{1-w}{w}$, and the third line omits the factor $K _ 2$ on the final constant term $+2\widetilde{\sigma}^2$ (read $+2\widetilde{\sigma}^2 K _ 2$, which does not affect the minimizer $\widehat{w}$).

**Note (addendum).** Mathematical completion: (1) *Well-posedness and convex QP structure*: Assume $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {m}) = K _ {m} \le n$ for each $m = 1, \dots, M$. The residual identity $\widehat{𝒆}(w) = (𝑰 _ {n} - 𝑷(w))𝒀 = \sum _ {m=1}^{M}w _ {m}\widehat{𝒆} _ {m} = \widehat{𝑬}w$ *relies on* $\sum _ {m=1}^{M}w _ {m} = 1$ ($𝑰 _ {n} = \sum _ {m=1}^{M}w _ {m}𝑰 _ {n}$). Because $\widehat{𝑬}^{\prime}\widehat{𝑬} \ge 0$ is symmetric positive semidefinite, $w \mapsto C(w) = w^{\prime}\widehat{𝑬}^{\prime}\widehat{𝑬}w + 2\widetilde{\sigma}^{2}𝑲^{\prime}w$ is continuous and convex on the nonempty compact simplex $𝒮$, so $\mathop{\mathrm{argmin}}\nolimits _ {w \in 𝒮}C(w)$ is nonempty and convex (unique whenever $\widehat{𝑬}v \ne 0$ for every nonzero $v \in ℝ^{M}$ with $𝟏 _ {M}^{\prime}v = 0$; note also that $𝒮$ requires only $M$ nonnegativity constraints $w _ {m} \ge 0$ plus $𝟏 _ {M}^{\prime}w = 1$, since $w _ {m} \le 1$ is automatically implied). For any deterministic $w \in 𝒮$, `Theorem 28.5` gives $𝔼[C(w) - 𝒆^{\prime}𝒆 \mid 𝑿] = 𝔼[\Vert\widehat{𝒎}(w) - 𝒎\Vert^{2} \mid 𝑿]$ under $𝔼[𝒆 \mid 𝑿] = 0$, $𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \sigma^{2}𝑰 _ {n}$, and $𝔼[\widetilde{\sigma}^{2} \mid 𝑿] = \sigma^{2}$ (noting $𝑷(w)$ is symmetric with $0 \le 𝑷(w) \le 𝑰 _ {n}$, though generally non-idempotent). (2) *Two nested models (*$M = 2$, $\mathop{\mathrm{col}}\nolimits(𝑿 _ {1}) \subset \mathop{\mathrm{col}}\nolimits(𝑿 _ {2})$, $K _ {1} \lt K _ {2}$): Since $𝑷 _ {2}𝑷 _ {1} = 𝑷 _ {1}$, $(𝑰 _ {n} - 𝑷 _ {1})(𝑰 _ {n} - 𝑷 _ {2}) = 𝑰 _ {n} - 𝑷 _ {2}$ and $\widehat{𝒆} _ {1}^{\prime}\widehat{𝒆} _ {1} - \widehat{𝒆} _ {2}^{\prime}\widehat{𝒆} _ {2} = 𝒀^{\prime}(𝑷 _ {2} - 𝑷 _ {1})𝒀 \ge 0$; when $\widehat{𝒆} _ {1}^{\prime}\widehat{𝒆} _ {1} \gt \widehat{𝒆} _ {2}^{\prime}\widehat{𝒆} _ {2}$ and $\widetilde{\sigma}^{2} \ge 0$, projecting the unconstrained parabola minimizer onto $[0, 1]$ yields $\widehat{w}$, while if $\widehat{𝒆} _ {1}^{\prime}\widehat{𝒆} _ {1} = \widehat{𝒆} _ {2}^{\prime}\widehat{𝒆} _ {2}$ and $\widetilde{\sigma}^{2} \gt 0$, $C(w)$ decreases linearly on $[0, 1]$ to its unique minimizer $\widehat{w} = 1$. (3) *Asymptotic optimality and regret dominance*: Hansen (2007, Theorem 1) proves $L _ {n}(\widehat{w} _ {\mathrm{mma}})/\inf _ {w \in 𝒮 _ {N}}L _ {n}(w) \xrightarrow{p} 1$ ($L _ {n}(w) = \Vert\widehat{𝒎}(w) - 𝒎\Vert^{2}$) over discrete weight grids $𝒮 _ {N} \subset 𝒮$ of nested models under $𝔼[\vert e _ {i}\vert^{4r} \mid X _ {i}] \le B \lt \infty$ and $\xi _ {n} := \inf _ {w \in 𝒮}R _ {n}(w) \to \infty$; Wan, Zhang, and Zou (2010, Theorem 1) extend asymptotic optimality $L _ {n}(\widehat{w} _ {\mathrm{mma}})/\inf _ {w \in 𝒮}L _ {n}(w) \xrightarrow{p} 1$ to the full continuous simplex $𝒮$ and non-nested models when $M^{2}/\xi _ {n}^{2r} \to 0$ (via $\sup _ {w \in 𝒮}\vert w^{\prime}𝑨w\vert \le \max _ {m,\ell}\vert A _ {m\ell}\vert$); and Hansen (2014, Theorem 1) proves asymptotic local-to-zero WMSE dominance over unrestricted OLS when consecutive nested models differ by at least ${4}$ regressors.

**Note.** Defines the Mallows model averaging (MMA) criterion $C(w)=w'\widehat{𝑬}'\widehat{𝑬}w+2\widetilde{\sigma}^2𝑲'w$ (where Footnote 7 notes $\widetilde{\sigma}^2$ is typically the bias-corrected least squares variance estimate from the largest model), simplex minimizer $\widehat{w} _ {\mathrm{mma}}$ (28.30) computed by quadratic programming, and closed-form Stein-Rule specialization for $M=2$ nested models. Section 28.28 Mallows Model Averaging. Source passage: Ch_28/Ch_28.md, lines 1390-1419, 1423-1435, 1442-1467; manuscript p. 909-911.

**Note (references).** (1) Hansen, Bruce E. (2007): “Least squares model averaging,” *Econometrica*, 75, 1175-1189. · [DOI 10.1111/j.1468-0262.2007.00785.x](https://doi.org/10.1111/j.1468-0262.2007.00785.x) (2) Hansen, Bruce E. (2014): “Model averaging, asymptotic risk, and regressor groups,” *Quantitative Economics*, 5, 495-530. · [DOI 10.3982/qe332](https://doi.org/10.3982/qe332) (3) Wan, Alan T. K., Xinyu Zhang, and Guohua Zou (2010): “Least squares model averaging by Mallows criterion,” *Journal of Econometrics*, 156, 277-283. · [DOI 10.1016/j.jeconom.2009.10.030](https://doi.org/10.1016/j.jeconom.2009.10.030)

---

### Definition (28.29 Jackknife Model Averaging estimator)

**Depends on:** Definition (28.8 leave-one-out cross-validation criterion), Definition 28.4, Definition (28.26 model averaging estimator and equal weighting)

**Statement.**
A disadvantage of Mallows selection is that the criterion is valid only when the errors are conditionally homoskedastic. In constrast, selection by cross-validation does not require homoskedasticity. Therefore it seems sensible to use cross-validation rather than Mallows to select the weight vectors. It turns out that this is a simple extension with excellent finite sample performance. In the Machine Learning literature this method is called **stacking**.

A fitted averaging regression (with fixed weights) can be written as

$$
    Y _ {i}=\sum _ {m=1}^{M} w _ {m} X _ {m i}^{\prime} \widehat{\beta} _ {m}+\widehat{e} _ {i}(w)
$$

where $\widehat{\beta} _ {m}$ are the least squares coefficient estimates from Model $m$. The corresponding leave-one-out equation is

$$
    Y _ {i}=\sum _ {m=1}^{M} w _ {m} X _ {m i}^{\prime} \widehat{\beta} _ {m,(-i)}+\widetilde{e} _ {i}(w)
$$

where $\widehat{\beta} _ {m,(-i)}$ are the least squares coefficient estimates from Model $m$ when observation $i$ is deleted. The leave-one-out prediction errors satisfy the simple relationship

$$
    \widetilde{e} _ {i}(w)=\sum _ {m=1}^{M} w _ {m} \widetilde{e} _ {m i}
$$

where $\widetilde{e} _ {m i}$ are the leave-one-out prediction errors for model $m$. In matrix notation $\widetilde{𝒆}(w)=\widetilde{𝑬} w$ where $\widetilde{𝑬}$ is the $n \times M$ matrix of leave-one-out prediction errors.

This means that the jackknife estimate of variance (or equivalently the cross-validation criterion) equals

$$
    \mathrm{CV}(w)=w^{\prime} \widetilde{𝑬}^{\prime} \widetilde{𝑬} w
$$

which is a quadratic function of the weight vector. The cross-validation choice for weight vector is the minimizer

$$
    \widehat{w} _ {\text {jma }}=\underset{w \in 𝒮}{\mathop{\mathrm{argmin}}\nolimits} \mathrm{CV}(w) . \qquad (28.31)
$$

Given the weights the coefficient estimates (and any other parameter of interest) are found by taking weighted averages of the model estimates using the weight vector $\widehat{w} _ {\text {jma }}$. B. E. Hansen and Racine (2012) call this the **Jackknife Model Averaging (JMA)** estimator.

**Referenced equations:**

$$
    \widehat{\theta}(w)=\sum _ {m=1}^{M} w _ {m} \widehat{\theta} _ {m} . \qquad (28.29)
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {m}) = K _ {m} \le n$ and leverage $h _ {m,ii} = X _ {mi}^{\prime}(𝑿 _ {m}^{\prime}𝑿 _ {m})^{-1}X _ {mi} \lt 1$ for all $i = 1, \dots, n$ and $m = 1, \dots, M$ so $\widetilde{𝒆} _ {m} = 𝑫 _ {m}\widehat{𝒆} _ {m}$ ($𝑫 _ {m} = \mathop{\mathrm{diag}}\nolimits((1 - h _ {m,11})^{-1}, \dots, (1 - h _ {m,nn})^{-1}){}$) is uniquely defined from a single full-sample OLS fit per model (`Theorem 3.7`). Crucially, the linear identity $\widetilde{e} _ {i}(w) = Y _ {i} - \sum _ {m=1}^{M}w _ {m}X _ {mi}^{\prime}\widehat{\beta} _ {m,(-i)} = \sum _ {m=1}^{M}w _ {m}\widetilde{e} _ {mi}$ ($\widetilde{𝒆}(w) = \widetilde{𝑬}w$) *requires* $\sum _ {m=1}^{M}w _ {m} = 1$ (otherwise an extra $(1 - \sum _ {m=1}^{M}w _ {m})Y _ {i}$ term appears). Because $\widetilde{𝑬}^{\prime}\widetilde{𝑬} \ge 0$ is symmetric positive semidefinite, $\mathrm{CV}(w) = w^{\prime}\widetilde{𝑬}^{\prime}\widetilde{𝑬}w = \Vert\widetilde{𝑬}w\Vert^{2}$ is convex and continuous on compact $𝒮$, guaranteeing existence of a global minimizer $\widehat{w} _ {\mathrm{jma}} \in 𝒮$ (and $n^{-1}\mathrm{CV}(w)$ has identical minimizers). To see why JMA remains valid under arbitrary *conditional heteroskedasticity* $𝔼[𝒆 \mid 𝑿] = 0$, $𝔼[𝒆𝒆^{\prime} \mid 𝑿] = \boldsymbol{\Sigma} = \mathop{\mathrm{diag}}\nolimits(\sigma _ {1}^{2}, \dots, \sigma _ {n}^{2})$ with independent errors (Hansen and Racine (2012, Theorem 1) and Hansen and Racine (2012, Theorem 2)), write the leave-one-out predictor vector as $\widetilde{𝒎}(w) = 𝒀 - \widetilde{𝒆}(w) = \widetilde{𝑷}(w)𝒀$ where $\widetilde{𝑷}(w) = \sum _ {m=1}^{M}w _ {m}(𝑰 _ {n} - 𝑫 _ {m}(𝑰 _ {n} - 𝑷 _ {m}))$ has *identically zero diagonal* $[\widetilde{𝑷}(w)] _ {ii} = \sum _ {m=1}^{M}w _ {m}(1 - (1 - h _ {m,ii})^{-1}(1 - h _ {m,ii})) = 0$ for all $i$. Hence $\widetilde{m} _ {i}(w)$ is conditionally independent of $e _ {i}$ given $𝑿$, so $𝔼[\mathrm{CV}(w) - 𝒆^{\prime}𝒆 \mid 𝑿] = 𝔼[\Vert\widetilde{𝒎}(w) - 𝒎\Vert^{2} \mid 𝑿] - 2𝔼[𝒆^{\prime}(\widetilde{𝒎}(w) - 𝒎) \mid 𝑿] = 𝔼[\Vert\widetilde{𝒎}(w) - 𝒎\Vert^{2} \mid 𝑿]$ exactly without estimating $\sigma _ {i}^{2}$; under $\max _ {1 \le m \le M}\max _ {1 \le i \le n}h _ {m,ii} \to 0$, $𝔼[\vert e _ {i}\vert^{4r} \mid X _ {i}] \le B \lt \infty$, and $\xi _ {n} = \inf _ {w \in 𝒮}R _ {n}(w) \to \infty$ (with finite $M$ or $M^{2}/\xi _ {n}^{2r} \to 0$), $\Vert\widetilde{𝒎}(w) - \widehat{𝒎}(w)\Vert^{2}/R _ {n}(w) \to 0$ uniformly on $𝒮$ and $L _ {n}(\widehat{w} _ {\mathrm{jma}})/\inf _ {w \in 𝒮}L _ {n}(w) \xrightarrow{p} 1$.

**Note.** Defines cross-validation model averaging (stacking / Jackknife Model Averaging, JMA) with criterion $\mathrm{CV}(w)=w'\widetilde{𝑬}'\widetilde{𝑬}w$, simplex minimizer $\widehat{w} _ {\text{jma}}$ (28.31), and weighted parameter estimator. Section 28.29 Jackknife (CV) Model Averaging. Source passage: Ch_28/Ch_28.md, lines 1475-1509; manuscript p. 911-912.

**Note (references).** (1) Hansen, Bruce E. and Jeffrey Racine (2012): “Jackknife model averaging,” *Journal of Econometrics*, 167, 38-46. · [DOI 10.1016/j.jeconom.2011.06.019](https://doi.org/10.1016/j.jeconom.2011.06.019)

---

### Definition (28.30 Granger-Ramanathan weights)

**Depends on:** Definition (28.7 hold-out evaluation criterion), Definition 28.4, Definition (28.26 model averaging estimator and equal weighting)

**Statement.**
Randomly split the sample into two parts: an estimation an an evaluation sample. Using the estimation sample, estimate the $M$ regression models, obtaining the coefficients $\widehat{\beta} _ {m}$. Using these coefficients and the evaluation sample construct the fitted values $\widetilde{Y} _ {m i}=X _ {m i}^{\prime} \widehat{\beta} _ {m}$ for the $M$ models. Then estimate the model weights by a least squares regression of $Y _ {i}$ on $\widetilde{Y} _ {m i}$ and no intercept using the evaluation sample. This regression is

$$
    Y _ {i}=\sum _ {m=1}^{M} \widehat{w} _ {m} \widetilde{Y} _ {m i}+\widehat{e} _ {i} .
$$

The least squares coefficients $\widehat{w} _ {m}$ are the **Granger-Ramanathan weights**.

Based on an informal argument Granger and Ramanathan (1984) recommended an unconstrained least squares regression to obtain the weights but this is not advised as this produces extremely erratic empirical weights, especially when $M$ is large. Instead, it is recommended to use constrained regression, imposing the constraints $\widehat{w} _ {m} \geq 0$ and $\sum _ {m=1}^{M} \widehat{w} _ {m}=1$. To impose the non-negativity constraints it is best to use quadratic programming.

**Note (addendum).** Mathematical completion: On an evaluation split of size $P = n - N$ with $P \times M$ out-of-sample prediction matrix $\widetilde{𝒀} _ {\mathrm{eval}} = [\widetilde{Y} _ {mi}]$, unconstrained OLS $\widehat{w} _ {\mathrm{OLS}} = (\widetilde{𝒀} _ {\mathrm{eval}}^{\prime}\widetilde{𝒀} _ {\mathrm{eval}})^{-1}\widetilde{𝒀} _ {\mathrm{eval}}^{\prime}𝒀 _ {\mathrm{eval}}$ requires $P \ge M$ and $\mathop{\mathrm{rank}}\nolimits(\widetilde{𝒀} _ {\mathrm{eval}}) = M$ (failing or exhibiting severe collinearity variance inflation when candidate models generate nearly identical forecasts $\widetilde{Y} _ {mi} \approx \widetilde{Y} _ {\ell i}$; note also that Granger and Ramanathan (1984) actually advocated adding an *unconstrained intercept* alongside unconstrained slopes to remove forecast bias). By contrast, simplex-constrained quadratic programming $\min _ {w \in 𝒮}\Vert 𝒀 _ {\mathrm{eval}} - \widetilde{𝒀} _ {\mathrm{eval}}w\Vert^{2}$ minimizes a continuous convex objective over compact $𝒮$, so a bounded solution $\widehat{w} \in 𝒮$ exists even when $M \gt P$ or $\widetilde{𝒀} _ {\mathrm{eval}}$ is rank-deficient.

**Note.** Defines hold-out forecast-combination Granger-Ramanathan weights by regressing evaluation-sample outcomes $Y _ i$ on out-of-sample fitted values $\widetilde{Y} _ {mi}$ without an intercept, recommending simplex constraints $\widehat{w}\in 𝒮$ via quadratic programming. Section 28.30 Granger-Ramanathan Averaging. Source passage: Ch_28/Ch_28.md, lines 1521-1529; manuscript p. 912.

**Note (references).** (1) Granger, Clive W. J. and Ramu Ramanathan (1984): “Improved methods of combining forecasts,” *Journal of Forecasting*, 3, 197-204. · [DOI 10.1002/for.3980030207](https://doi.org/10.1002/for.3980030207)

---

### Definition (28.32 non-central chi-square density expansion)

**Depends on:** none

**Statement.**
Before providing the proof of Theorem 28.10 we present two technical results related to the noncentral chi-square density function with degree of freedom $K$ and non-centrality parameter $\lambda$ which equals

$$
    f _ {K}(x, \lambda)=\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} f _ {K+2 i}(x) \qquad (28.37)
$$

where $f _ {r}(x)=\frac{x^{r / 2-1} e^{-x / 2}}{\left.2^{r / 2} \Gamma(r / 2)\right)}$ is the $\chi _ {K}^{2}$ density function.

**Note (printed slip).** In the inline formula for $f _ r(x)$, the denominator prints $2^{r/2}\Gamma(r/2))$ with an extra closing parenthesis, and the prose calls $f _ r(x)$ the $\chi _ K^2$ density function instead of the $\chi _ r^2$ density function.

**Note (addendum).** Mathematical completion: Complementing the printed-slip note on $f _ {r}(x) = \frac{x^{r/2 - 1}e^{-x/2}}{2^{r/2}\Gamma(r/2)}$ ($x \gt 0$, $r \gt 0$), well-posedness of (28.37) requires $x \gt 0$, $K \gt 0$, and ${\lambda \ge 0}$, using the convention $0^{0} := 1$ at $\lambda = 0$ so only the $i = 0$ term survives ($f _ {K}(x, 0) = f _ {K}(x){}$). Since every summand is nonnegative on $(0, \infty)$ and $\int _ {0}^{\infty}f _ {K+2i}(x)\thinspace dx = 1$, Tonelli's theorem gives $\int _ {0}^{\infty}f _ {K}(x, \lambda)\thinspace dx = \sum _ {i=0}^{\infty}\frac{e^{-\lambda/2}(\lambda/2)^{i}}{i!} = 1$, expressing $\chi _ {K}^{2}(\lambda)$ as a $\mathop{\mathrm{Poisson}}\nolimits(\lambda/2)$ mixture of central $\chi _ {K+2i}^{2}$ distributions (`hansen_2022_probabilitystatistics :: Definition (3.19 non-central chi-square distribution)`).

**Note.** Poisson-mixture series representation (28.37) of the non-central chi-square density $f _ K(x,\lambda)$ with $K$ degrees of freedom and non-centrality parameter $\lambda$. Section 28.32 Technical Proofs. Source passage: Ch_28/Ch_28.md, lines 1832-1838; manuscript p. 918.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

---

### Theorem 28.16

**Depends on:** Definition (28.32 non-central chi-square density expansion)

**Regime.** Deterministic analytical identity for the non-central chi-square density $f _ K(x,\lambda)$ in (28.37) for $x\gt0$, $K\geq 1$, and ${\lambda\geq 0}$.

**Delivers.** Recursive identity $f _ K(x,\lambda)=\frac{K}{x}f _ {K+2}(x,\lambda)+\frac{\lambda}{x}f _ {K+4}(x,\lambda)$.

**Statement.**
**Theorem 28.16** The non-central chi-square density function (28.37) obeys the recursive relationship $f _ {K}(x, \lambda)=\frac{K}{x} f _ {K+2}(x, \lambda)+\frac{\lambda}{x} f _ {K+4}(x, \lambda)$.

**Referenced equations:**

$$
    f _ {K}(x, \lambda)=\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} f _ {K+2 i}(x) \qquad (28.37)
$$

**Proof.** Not proved in source. The book says: "The proof of Theorem 28.16 is a straightforward manipulation of the non-central chi-square density function (28.37)."

**Note (addendum).** Mathematical completion (omitted proof of the non-central chi-square density recurrence): Assume $x \gt 0$, $K \gt 0$, and ${\lambda \ge 0}$ (with $0^{0} := 1$ at $\lambda = 0$; cf. `hansen_2022_probabilitystatistics :: Result (15.9 noncentral chi-square density recurrence)`). First, for any $r \gt 0$ and $x \gt 0$, the Gamma functional equation $\Gamma(\frac{r + 2}{2}) = \frac{r}{2}\Gamma(\frac{r}{2})$ (`hansen_2022_probabilitystatistics :: Theorem A.28`) yields $\frac{r}{x}f _ {r+2}(x) = \frac{r}{x}\frac{x^{r/2}e^{-x/2}}{2^{(r+2)/2}\frac{r}{2}\Gamma(r/2)} = \frac{x^{r/2 - 1}e^{-x/2}}{2^{r/2}\Gamma(r/2)} = f _ {r}(x)$. Expanding $f _ {K+2}(x, \lambda)$ and $f _ {K+4}(x, \lambda)$ via (28.37) gives $\frac{K}{x}f _ {K+2}(x, \lambda) + \frac{\lambda}{x}f _ {K+4}(x, \lambda) = \sum _ {i=0}^{\infty}\frac{e^{-\lambda/2}}{i!}(\frac{\lambda}{2})^{i}\frac{K}{x}f _ {K+2i+2}(x) + \sum _ {i=0}^{\infty}\frac{e^{-\lambda/2}}{i!}\frac{2(\lambda/2)^{i+1}}{x}f _ {K+2(i+1)+2}(x)$. Re-indexing the second sum by $j = i + 1 \ge 1$ and using $\frac{2}{(j - 1)!} = \frac{2j}{j!}$ (which equals ${0}$ at $j = 0$) merges the two absolutely convergent series into $\sum _ {j=0}^{\infty}\frac{e^{-\lambda/2}}{j!}(\frac{\lambda}{2})^{j}\frac{K + 2j}{x}f _ {K+2j+2}(x) = \sum _ {j=0}^{\infty}\frac{e^{-\lambda/2}}{j!}(\frac{\lambda}{2})^{j}f _ {K+2j}(x) = f _ {K}(x, \lambda)$, applying $\frac{r}{x}f _ {r+2}(x) = f _ {r}(x)$ at $r = K + 2j \gt 0$.

**Note.** Section 28.32 Technical Proofs. Source passage: Ch_28/Ch_28.md, lines 1840-1840; manuscript p. 918.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/ShrinkageRisk.lean#L213-L220)

---

### Theorem 28.17

**Depends on:** Definition (28.32 non-central chi-square density expansion), Theorem 28.16

**Regime.** Multivariate normal vector $X\sim\mathrm{N}(\theta,𝑰 _ K)$ with $\lambda=\theta'\theta$ and measurable function $h(u)$ for which the expectations exist (Bock 1975, Theorems A and B).

**Delivers.** Non-central chi-square moment identities $𝔼[Xh(X'X)]=\theta 𝔼[h(Q _ {K+2})]$ and $𝔼[X'Xh(X'X)]=K𝔼[h(Q _ {K+2})]+\lambda 𝔼[h(Q _ {K+4})]$ where $Q _ r\sim\chi _ r^2(\lambda)$.

**Statement.**
**Theorem 28.17** If $X \sim \mathrm{\nobreakspace N}\left(\theta, 𝑰 _ {K}\right)$ then for any function $h(u)$

$$
    \begin{aligned}
    𝔼\left[X h\left(X^{\prime} X\right)\right] & =\theta 𝔼\left[h\left(Q _ {K+2}\right)\right]  \qquad (28.38)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[X^{\prime} X h\left(X^{\prime} X\right)\right] & =K 𝔼\left[h\left(Q _ {K+2}\right)\right]+\lambda 𝔼\left[h\left(Q _ {K+4}\right)\right] \qquad (28.39)
    \end{aligned}
$$

where $\lambda=\theta^{\prime} \theta$ and $Q _ {r} \sim \chi _ {r}^{2}(\lambda)$, a non-central chi-square random variable with $r$ degrees of freedom and non-centrality parameter $\lambda$.

**Referenced equations:**

$$
    f _ {K}(x, \lambda)=\sum _ {i=0}^{\infty} \frac{e^{-\lambda / 2}}{i!}\left(\frac{\lambda}{2}\right)^{i} f _ {K+2 i}(x) \qquad (28.37)
$$

**Proof.**
To show (28.38) we first show that for $Z \sim \mathrm{\nobreakspace N}(\mu, 1)$ then for any function $g(u)$

$$
    𝔼\left[Z g\left(Z^{2}\right)\right]=\mu 𝔼\left[g\left(Q _ {3}\right)\right] . \qquad (28.40)
$$

Assume ${\mu\gt0}$. Using the change-of-variables $y=x^{2}$

$$
    \begin{aligned}
    𝔼\left[Z g\left(Z^{2}\right)\right] & =\int _ {-\infty}^{\infty} \frac{x}{\sqrt{2 \pi}} g\left(x^{2}\right) \exp \left(-\frac{1}{2}(x-\mu)^{2}\right) d x \cr
    & =\int _ {0}^{\infty} \frac{y}{2 \sqrt{2 \pi}} e^{-\left(y+\mu^{2}\right) / 2}\left(e^{\sqrt{y} \mu}-e^{-\sqrt{y} \mu}\right) g(y) d y . \qquad (28.41)
    \end{aligned}
$$

By expansion and Legendre's duplication formula

$$
    e^{x}-e^{-x}=2 \sum _ {i=0}^{\infty} \frac{x^{1+2 i}}{(1+2 i)!}=\sqrt{\pi} x \sum _ {i=0}^{\infty} \frac{\left(x^{2} / 2\right)^{i}}{2^{i} i!\Gamma(i+3 / 2)} .
$$

Then (28.41) equals

$$
    \mu \int _ {0}^{\infty} y e^{-\left(y+\mu^{2}\right) / 2} \sum _ {i=0}^{\infty} \frac{\left(\mu^{2} / 2\right)^{i} y^{i+1 / 2}}{2^{3 / 2+i} i!\Gamma(i+3 / 2)} g(y) d y=\mu \int _ {0}^{\infty} y f _ {3}\left(y, \mu^{2}\right) g(y) d y=\mu 𝔼\left[g\left(Q _ {3}\right)\right]
$$

where $f _ {3}(y, \lambda)$ is the non-central chi-square density (28.37) with 3 degrees of freedom. This is (28.40).

Take the $j^{t h}$ row of (28.38). Write $X^{\prime} X=X _ {j}^{2}+J$, where $X _ {j} \sim \mathrm{\nobreakspace N}\left(\theta _ {j}, 1\right)$ and $J \sim \chi _ {K-1}^{2}\left(\lambda-\theta _ {j}^{2}\right)$ are independent. Setting $g(u)=h(u+J)$ and using (28.41)

$$
    \begin{aligned}
    𝔼\left[X _ {j} h\left(X^{\prime} X\right)\right] & =𝔼\left[X _ {j} h\left(X _ {j}^{2}+J\right)\right] \cr
    & =𝔼\left[𝔼\left[X _ {j} g\left(X _ {j}^{2}\right) \mid J\right]\right] \cr
    & =𝔼\left[\theta _ {j} 𝔼\left[g\left(Q _ {3}\right) \mid J\right]\right] \cr
    & =\theta _ {j} 𝔼\left[h\left(Q _ {3}+J\right)\right] \cr
    & =\theta _ {j} 𝔼\left[h\left(Q _ {K+2}\right)\right]
    \end{aligned}
$$

which is (28.38). The final equality uses the fact that $Q _ {3}+J \sim Q _ {K+2}$.

Observe that $X^{\prime} X$ has density $f _ {K}(x, \lambda)$. Using Theorem 28.16

$$
    \begin{aligned}
    𝔼\left[X^{\prime} X\left(X^{\prime} X\right)\right] & =\int _ {0}^{\infty} x h(x) f _ {K}(x, \lambda) d x \cr
    & =K \int _ {0}^{\infty} h(x) f _ {K+2}(x, \lambda) d x+\lambda \int _ {0}^{\infty} h(x) f _ {K+4}(x, \lambda) d x \cr
    & =K 𝔼\left[h\left(Q _ {K+2}\right)\right]+\lambda 𝔼\left[h\left(Q _ {K+4}\right)\right]
    \end{aligned}
$$

which is (28.39).

**Note (printed slip).** In (28.41) and the display evaluating (28.41), an extraneous factor $y$ appears in the integrand: under $y=x^2$ ($x=\pm\sqrt{y}$, $dx=\frac{dy}{2\sqrt{y}}$), $x\thinspace dx=\pm\frac{1}{2}dy$, so $\frac{y}{2\sqrt{2\pi}}$ and $y f _ 3(y,\mu^2)$ should read $\frac{1}{2\sqrt{2\pi}}$ and $f _ 3(y,\mu^2)$.

**Note (printed slip).** In the multivariate step for (28.38), the text cites (28.41) where the univariate identity (28.40) is meant; in the final display for (28.39), the left-hand side prints $𝔼[X'X(X'X)]$ with the function symbol $h$ omitted (read $𝔼[X'X h(X'X)]$).

**Note (addendum).** Mathematical completion (exact integrability hypotheses, omitted ${\mu \le 0}$ and $K = 1$ cases, and Fubini justification for Bock (1975, Theorems A and B)): Complementing the printed-slip notes: (1) *Exact hypotheses*: Assume $K \ge 1$ and $h : [0, \infty) \to ℝ$ is Borel measurable. Identity (28.39) holds in $[0, \infty]$ for every nonnegative Borel $h \ge 0$ by Tonelli's theorem, and in $ℝ$ whenever $𝔼[X^{\prime}X\vert h(X^{\prime}X)\vert] \lt \infty$ ($\iff 𝔼\vert h(Q _ {K+2})\vert \lt \infty$ and $\lambda 𝔼\vert h(Q _ {K+4})\vert \lt \infty$); identity (28.38) holds whenever $𝔼[\Vert X\Vert\thinspace\vert h(X^{\prime}X)\vert] \lt \infty$ and $𝔼\vert h(Q _ {K+2})\vert \lt \infty$ (note that by Cauchy–Schwarz and (28.39) applied to $\vert h\vert$, $𝔼[X^{\prime}X\vert h(X^{\prime}X)\vert] \lt \infty$ and $𝔼\vert h(X^{\prime}X)\vert \lt \infty$—i.e. $𝔼[(1 + X^{\prime}X)\vert h(X^{\prime}X)\vert] \lt \infty$—suffices for both (28.38) and (28.39) simultaneously). (2) *Omitted* $\mu = 0$ *and* ${\mu \lt 0}$ *cases in (28.40)*: The printed proof assumes ${\mu \gt 0}$. When $\mu = 0$, $Z \sim \mathrm{N}(0, 1)$ satisfies $-Z \stackrel{d}{=} Z$, so for $Zg(Z^{2}) \in L^{1}$ oddness gives $𝔼[Zg(Z^{2})] = -𝔼[Zg(Z^{2})] = 0 = 0\cdot 𝔼[g(Q _ {3})]$; when ${\mu \lt 0}$, setting $\widetilde{Z} := -Z \sim \mathrm{N}(-\mu, 1)$ with $-\mu \gt 0$ and applying the ${\mu \gt 0}$ case gives $𝔼[Zg(Z^{2})] = -𝔼[\widetilde{Z}g(\widetilde{Z}^{2})] = -(-\mu)𝔼[g(Q _ {3})] = \mu 𝔼[g(Q _ {3})]$ since $(-\mu)^{2} = \mu^{2}$. (3) *Duplication formula and Fubini interchange for* ${\mu \gt 0}$: Legendre's duplication identity $(2i + 1)! = \frac{2^{2i+1}}{\sqrt{\pi}}i!\Gamma(i + \frac{3}{2})$ (`hansen_2022_probabilitystatistics :: Theorem A.28`) yields $\frac{2x^{2i+1}}{(2i + 1)!} = \sqrt{\pi}x\frac{(x^{2}/2)^{i}}{2^{i}i!\Gamma(i + 3/2)}$; with $x = \sqrt{y}\mu \gt 0$ (and the extraneous factor $y$ removed per the printed-slip note), summing the moduli of the series terms before integrating gives $\int _ {0}^{\infty}\frac{1}{2\sqrt{2\pi}}e^{-(y + \mu^{2})/2}(e^{\sqrt{y}\mu} + e^{-\sqrt{y}\mu})\vert g(y)\vert\thinspace dy = 𝔼[\vert Z\vert\thinspace\vert g(Z^{2})\vert] \lt \infty$, justifying Fubini's theorem to interchange $\int _ {0}^{\infty}$ and $\sum _ {i=0}^{\infty}$. (4) *Multivariate reduction*: For $K = 1$, (28.38) is (28.40) directly ($J \equiv 0$); for $K \ge 2$, $X _ {1}, \dots, X _ {K}$ are independent (`Theorem 5.3`), so $X _ {j} \perp J := \sum _ {\ell \ne j}X _ {\ell}^{2} \sim \chi _ {K-1}^{2}(\lambda - \theta _ {j}^{2})$, and representing independent $Q _ {3} = \Vert W _ {1}\Vert^{2}$ ($W _ {1} \sim \mathrm{N}((\theta _ {j}, 0, 0)^{\prime}, 𝑰 _ {3}){}$) and $J = \Vert W _ {2}\Vert^{2}$ ($W _ {2} \sim \mathrm{N}(\theta _ {-j}, 𝑰 _ {K-1}){}$) proves $Q _ {3} + J = \Vert(W _ {1}^{\prime}, W _ {2}^{\prime})^{\prime}\Vert^{2} \sim \chi _ {K+2}^{2}(\lambda)$.

**Note.** Section 28.32 Technical Proofs. Source passage: Ch_28/Ch_28.md, lines 1846-1860; proof lines 1862-1915; manuscript p. 918.

**Note (references).** (1) Bock, Mary Ellen (1975): “Minimax estimators of the mean of a multivariate normal distribution,” *The Annals of Statistics*, 3, 209-218. · [DOI 10.1214/aos/1176343009](https://doi.org/10.1214/aos/1176343009) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/NoncentralMoments.lean#L351-L413). Also: [`theorem_28_17_radial`](../../../lean/Hansen_METRICS/Ch28/NoncentralMoments.lean#L415-L435)

---

[Previous part](part_06.md) · End of [`ch28`](../ch28.md)
