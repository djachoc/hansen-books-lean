[Econometrics: records](../README.md) / [`exercises_ch04`](README.md)

### Exercise 4.21

**Depends on:** Definition (4.9 generalized least squares estimator)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 4.21** The model is

$$
    \begin{aligned}
    Y _ {i} & =X _ {i}^{\prime} \beta+e _ {i} \cr
    𝔼\left[e _ {i} \mid X _ {i}\right] & =0 \cr
    𝔼\left[e _ {i}^{2} \mid X _ {i}\right] & =\sigma _ {i}^{2} \cr
    \Sigma & =\mathop{\mathrm{diag}}\nolimits\left\lbrace\sigma _ {1}^{2}, \ldots, \sigma _ {n}^{2}\right\rbrace .
    \end{aligned}
$$

The parameter $\beta$ is estimated by OLS $\widehat{\beta}=\left(𝑿^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒀$ and GLS $\widetilde{\beta}=\left(𝑿^{\prime} \Sigma^{-1} 𝑿\right)^{-1} 𝑿^{\prime} \Sigma^{-1} 𝒀$. Let $\widehat{𝒆}=𝒀-𝑿 \widehat{\beta}$ and $\widetilde{𝒆}=𝒀-𝑿 \widetilde{\beta}$ denote the residuals. Let $\widehat{R}^{2}=1-\widehat{𝒆}^{\prime} \widehat{𝒆} /\left(𝒀^{\ast \prime} 𝒀^{\ast}\right)$ and $\widetilde{R}^{2}=1-\widetilde{𝒆}^{\prime} \widetilde{𝒆} /\left(𝒀^{\ast \prime} 𝒀^{\ast}\right)$ denote the equation $R^{2}$ where $𝒀^{\ast}=𝒀-\bar{Y}$. If the error $e _ {i}$ is truly heteroskedastic will $\widehat{R}^{2}$ or $\widetilde{R}^{2}$ be smaller?

**Note (addendum).** Mathematical completion (problem hypotheses): Requires $n \ge k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, $\sigma _ {i}^{2} \gt 0$ for all $i = 1, \dots, n$ (so $\Sigma = \mathop{\mathrm{diag}}\nolimits(\sigma _ {1}^{2}, \dots, \sigma _ {n}^{2}) \gt 𝟎$ is invertible), and $𝒀^{\ast\prime}𝒀^{\ast} = \sum _ {i=1}^{n}(Y _ {i} - \bar{Y})^{2} \gt 0$; note also that strict inequality versus weak inequality between $\widehat{R}^{2}$ and $\widetilde{R}^{2}$ depends on whether $\widehat{\beta} \ne \widetilde{\beta}$ on the realized sample.

**Note.** Section 4.25 Exercises. Source passage: Ch_04/Ch_04.md, lines 1901-1912; manuscript p. 137.
