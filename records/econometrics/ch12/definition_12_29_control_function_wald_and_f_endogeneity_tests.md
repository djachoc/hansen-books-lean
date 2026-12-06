[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.29 control function Wald and F endogeneity tests)

**Depends on:** Definition (12.28 control function regression)

**Statement.**
The 2SLS estimator allows the regressor $X _ {2}$ to be endogenous, meaning that $X _ {2}$ is correlated with the structural error $e$. If this correlation is zero then $X _ {2}$ is exogenous and the structural equation can be estimated by least squares. This is a testable restriction. Effectively, the null hypothesis is

$$
    ℍ _ {0}: 𝔼\left[X _ {2} e\right]=0
$$

with the alternative

$$
    ℍ _ {1}: 𝔼\left[X _ {2} e\right] \neq 0 .
$$

The maintained hypothesis is $𝔼[Z e]=0$. Since $X _ {1}$ is a component of $Z$ this implies $𝔼\left[X _ {1} e\right]=0$. Consequently we could alternatively write the null as $ℍ _ {0}: 𝔼[X e]=0$ (and some authors do so).

Recall the control function regression (12.59)

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+u _ {2}^{\prime} \alpha+\nu \cr
    \alpha & =\left(𝔼\left[u _ {2} u _ {2}^{\prime}\right]\right)^{-1} 𝔼\left[u _ {2} e\right] .
    \end{aligned}
$$

Specifically, estimate the reduced form by least squares

$$
    X _ {2 i}=\widehat{\Gamma} _ {12}^{\prime} Z _ {1 i}+\widehat{\Gamma} _ {22}^{\prime} Z _ {2 i}+\widehat{u} _ {2 i}
$$

to obtain the residuals. Then estimate the control function by least squares

$$
    Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{u} _ {2 i}^{\prime} \widehat{\alpha}+\widehat{\nu} _ {i} . \qquad (12.63)
$$

Let $W, W^{0}$ and $F=W^{0} / k _ {2}$ denote the Wald, homoskedastic Wald, and $F$ statistics for $\alpha=0$.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+u _ {2}^{\prime} \alpha+\nu  \qquad (12.59)\cr
    𝔼\left[X _ {1} \nu\right] & =0 \cr
    𝔼\left[X _ {2} \nu\right] & =0 \cr
    𝔼\left[u _ {2} \nu\right] & =0 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: In the estimated control-function OLS regression (12.63) ($Y _ {i} = X _ {1i}^{\prime}\widehat{\beta} _ {1} + X _ {2i}^{\prime}\widehat{\beta} _ {2} + \widehat{u} _ {2i}^{\prime}\widehat{\alpha} + \widehat{\nu} _ {i}$, which has $k _ {1} + 2k _ {2}$ total regressors), let $𝑫 := [𝑿 _ {1}, 𝑿 _ {2}, \widehat{𝑼} _ {2}] \in ℝ^{n \times (k _ {1} + 2k _ {2})}$. Assuming $\mathop{\mathrm{rank}}\nolimits(𝑫) = k _ {1} + 2k _ {2}$ (which holds if and only if $𝒁^{\prime}𝒁 \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝑴 _ {1}𝒁 _ {2}\widehat{\Gamma} _ {22}) = k _ {2}$—i.e., $\mathop{\mathrm{rank}}\nolimits(𝑷 _ {𝒁}𝑿) = k$—and $\widehat{𝑼} _ {2}^{\prime}\widehat{𝑼} _ {2} = 𝑿 _ {2}^{\prime}𝑴 _ {𝒁}𝑿 _ {2} \gt 0$, necessitating $\ell _ {2} \ge k _ {2}$ and $n \gt k _ {1} + 2k _ {2}$), the heteroskedasticity-robust Wald statistic $W$ is the *standard unadjusted OLS* Eicker–Huber–White Wald statistic for $\alpha = 0$ in (12.63), namely $W = n\widehat{\alpha}^{\prime}\big(\big[(n^{-1}𝑫^{\prime}𝑫)^{-1}(n^{-1}\sum _ {i=1}^{n}D _ {i}D _ {i}^{\prime}\widehat{\nu} _ {i}^{2})(n^{-1}𝑫^{\prime}𝑫)^{-1}\big] _ {\alpha\alpha}\big)^{-1}\widehat{\alpha}$, while $W^{0} = \widehat{\alpha}^{\prime}(\widehat{𝑼} _ {2}^{\prime}𝑴 _ {𝑿}\widehat{𝑼} _ {2})\widehat{\alpha}/s _ {\nu}^{2}$ and $F = W^{0}/k _ {2}$ use the degrees-of-freedom-adjusted error variance $s _ {\nu}^{2} := (n - k _ {1} - 2k _ {2})^{-1}\sum _ {i=1}^{n}\widehat{\nu} _ {i}^{2}$ so `Theorem 12.15` holds in exact finite samples.

**Note.** Formulates the endogeneity test of $ℍ _ 0: 𝔼[X _ 2 e] = 0$ via $ℍ _ 0: \alpha = 0$ in the estimated control function regression (12.63) using the Wald, homoskedastic Wald, and $F$ statistics $W$, $W^0$, and $F = W^0 / k _ 2$. Section 12.29 Endogeneity Tests. Source passage: Ch_12/Ch_12.md, lines 2020-2041, 2045-2057; manuscript p. 372-373.
