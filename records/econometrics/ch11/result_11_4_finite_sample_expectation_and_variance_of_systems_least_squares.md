[Econometrics: records](../README.md) / [`ch11`](README.md)

### Result (11.4 finite-sample expectation and variance of systems least squares)

**Depends on:** Definition (11.2 multivariate regression system), Definition (11.2 multivariate regression with common regressors), Result (11.3 matrix representation of systems least squares), Theorem A.7

**Regime.** Mutually independent observations; conditional mean-zero errors E[e &#124; X] = 0 (11.7); nonsingular stacked regressor design; optional common regressors and conditional homoskedasticity E[ee' &#124; X] = Sigma (11.8).

**Delivers.** Exact conditional unbiasedness E[beta_hat &#124; X] = beta and exact conditional variance formulas for systems OLS under general heteroskedasticity, common regressors, conditional homoskedasticity, and both.

**Statement.**
We can calculate the finite-sample expectation and variance of $\widehat{\beta}$ under the conditional expectation assumption

$$
    𝔼[e \mid X]=0 \qquad (11.7)
$$

where $X$ is the union of the regressors $X _ {j}$. Equation (11.7) is equivalent to $𝔼\left\lfloor Y _ {j} \mid X\right\rfloor=X _ {j}^{\prime} \beta _ {j}$, which means that the regression model is correctly specified.

Taking conditional expectations we find $𝔼[\widehat{\beta} \mid 𝑿]=\beta$. Consequently, systems least squares is unbiased under correct specification.

It follows that

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \Sigma _ {i} \bar{X} _ {i}\right)\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} .
$$

When the regressors are common so that $\bar{X} _ {i}=𝑰 _ {m} \otimes X _ {i}^{\prime}$ then the covariance matrix can be written as

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\left(𝑰 _ {m} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right)\left(\sum _ {i=1}^{n}\left(\Sigma _ {i} \otimes X _ {i} X _ {i}^{\prime}\right)\right)\left(𝑰 _ {m} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right) .
$$

If the errors are conditionally homoskedastic

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

then the covariance matrix simplifies to

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \Sigma \bar{X} _ {i}\right)\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} .
$$

If both simplifications (common regressors and conditional homoskedasticity) hold then we have the considerable simplication

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\Sigma \otimes\left(𝑿^{\prime} 𝑿\right)^{-1} .
$$

**Proof.**
We can center the estimator as

$$
    \widehat{\beta}-\beta=\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} 𝒆\right)=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} e _ {i}\right) .
$$

To compute the variance of the estimator, define the conditional covariance matrix of the errors of the $i^{t h}$ observation $𝔼\left[e _ {i} e _ {i}^{\prime} \mid X _ {i}\right]=\Sigma _ {i}$ which in general is a function of $X _ {i}$. If the observations are mutually independent then

$$
    𝔼\left[𝒆 𝒆^{\prime} \mid 𝑿\right]=𝔼\left[\left.\left(\begin{array}{cccc}
    e _ {1} e _ {1}^{\prime} & e _ {1} e _ {2}^{\prime} & \cdots & e _ {1} e _ {n}^{\prime} \cr
    \vdots & \ddots & & \vdots \cr
    e _ {n} e _ {1}^{\prime} & e _ {n} e _ {2}^{\prime} & \cdots & e _ {n} e _ {n}^{\prime}
    \end{array}\right) \right\rvert\thinspace 𝑿\right]=\left(\begin{array}{cccc}
    \Sigma _ {1} & 0 & \cdots & 0 \cr
    \vdots & \ddots & & \vdots \cr
    0 & 0 & \cdots & \Sigma _ {n}
    \end{array}\right) .
$$

Also, by independence across observations,

$$
    \mathop{\mathrm{var}}\nolimits\left[\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} e _ {i} \mid 𝑿\right]=\sum _ {i=1}^{n} \mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {i}^{\prime} e _ {i} \mid X _ {i}\right]=\sum _ {i=1}^{n} \bar{X} _ {i}^{\prime} \Sigma _ {i} \bar{X} _ {i} .
$$

**Note (printed slip).** Following (11.7), the conditional expectation is printed with floor delimiters as $𝔼\lfloor Y _ {j}\mid X\rfloor=X _ {j}^{\prime}\beta _ {j}$; read $𝔼[Y _ {j}\mid X]=X _ {j}^{\prime}\beta _ {j}$.

**Note (addendum).** Mathematical completion: Let $𝑿 _ {\mathrm{all}} := (X _ {1i}, \dots, X _ {mi}) _ {i=1}^{n}$ denote the full-sample regressor array, and evaluate conditional moments on the $\sigma(𝑿 _ {\mathrm{all}})$-measurable event $A _ {n} := \lbrace\overline{𝑿}^{\prime}\overline{𝑿} \gt 0\rbrace$ (assumed to have $ℙ(A _ {n}) = 1$, or interpret conditional expectations on $A _ {n}$). (1) *Hypotheses and counterexample*: Conditional unbiasedness $𝔼[\widehat{\beta} \mid 𝑿 _ {\mathrm{all}}] = \beta$ requires $𝔼[\Vert e _ {i}\Vert \mid 𝑿 _ {\mathrm{all}}] \lt \infty$ a.s. and full-sample strict exogeneity $𝔼[e _ {i} \mid 𝑿 _ {\mathrm{all}}] = 0$ a.s. for all $i = 1, \dots, n$, which follows from single-observation (11.7) $𝔼[e _ {i} \mid X _ {i}] = 0$ when $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are mutually independent across $i$ (without cross-observation independence, single-period $𝔼[e _ {i} \mid X _ {i}] = 0$ fails to imply unbiasedness: in a scalar $\mathrm{AR}(1)$ $Y _ {i} = \beta Y _ {i-1} + e _ {i}$ with ${\vert\beta\vert \lt 1}$ and i.i.d. $e _ {i}$, $𝔼[e _ {i} \mid Y _ {i-1}] = 0$ holds yet $𝔼[\widehat{\beta} \mid 𝑿 _ {\mathrm{all}}] \ne \beta$), while the conditional variance formulas additionally require $𝔼[\Vert e _ {i}\Vert^{2} \mid X _ {i}] \lt \infty$ a.s. (2) *Omitted Kronecker derivations*: Under mutual independence across $i$, $𝔼[e _ {i}e _ {\ell}^{\prime} \mid 𝑿 _ {\mathrm{all}}] = 𝔼[e _ {i} \mid X _ {i}]𝔼[e _ {\ell}^{\prime} \mid X _ {\ell}] = 0$ for $i \ne \ell$ and $𝔼[e _ {i}e _ {i}^{\prime} \mid 𝑿 _ {\mathrm{all}}] = \Sigma _ {i}$, so $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿 _ {\mathrm{all}}] = (\overline{𝑿}^{\prime}\overline{𝑿})^{-1}(\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma _ {i}\bar{X} _ {i})(\overline{𝑿}^{\prime}\overline{𝑿})^{-1}$. When $X _ {j i} = X _ {i}$ so $\bar{X} _ {i} = 𝑰 _ {m} \otimes X _ {i}^{\prime}$, `Theorem A.7` parts 1, 2, 4, and 7 (Magnus and Neudecker (2019, eqs. (2.3), (2.6) and (2.8))) give $\overline{𝑿}^{\prime}\overline{𝑿} = \sum _ {i=1}^{n}(𝑰 _ {m} \otimes X _ {i})(𝑰 _ {m} \otimes X _ {i}^{\prime}) = 𝑰 _ {m} \otimes (𝑿^{\prime}𝑿)$, $(\overline{𝑿}^{\prime}\overline{𝑿})^{-1} = 𝑰 _ {m} \otimes (𝑿^{\prime}𝑿)^{-1}$, and $\bar{X} _ {i}^{\prime}\Sigma _ {i}\bar{X} _ {i} = (𝑰 _ {m} \otimes X _ {i})(\Sigma _ {i} \otimes 1)(𝑰 _ {m} \otimes X _ {i}^{\prime}) = \Sigma _ {i} \otimes (X _ {i}X _ {i}^{\prime})$, yielding the second variance display; if also $\Sigma _ {i} = \Sigma$, bilinearity of $\otimes$ gives $\sum _ {i=1}^{n}(\Sigma \otimes X _ {i}X _ {i}^{\prime}) = \Sigma \otimes (𝑿^{\prime}𝑿)$ and $(𝑰 _ {m} \otimes (𝑿^{\prime}𝑿)^{-1})(\Sigma \otimes 𝑿^{\prime}𝑿)(𝑰 _ {m} \otimes (𝑿^{\prime}𝑿)^{-1}) = \Sigma \otimes (𝑿^{\prime}𝑿)^{-1}$.

**Note.** Section 11.4 centers the estimator before taking conditional expectations and computes the conditional variance of the stacked score sum using mutual independence across observations. Section 11.4 Expectation and Variance of Systems Least Squares. Source passage: Ch_11/Ch_11.md, lines 230-236, 244-244, 266-294; proof lines 238-242, 246-264; manuscript p. 310-311.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L597-L1017)
