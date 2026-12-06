[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.16 two-step factor-augmented regression estimator)

**Depends on:** Definition (11.12 sample principal components), Definition (11.14 approximate factor model and least squares estimator), Definition (11.16 factor-augmented regression model)

**Statement.**
The model is typically estimated in multiple steps. First, the factor loadings $\Lambda$ and factors $F _ {i}$ are estimated by factor regression. In the case of principal-components estimation the factor estimates are the scaled ${ }^{2}$ principal components $\widehat{F} _ {i}=\widehat{𝑫}^{-1} \widehat{\Lambda}^{\prime} X _ {i}$. Second, $Y$ is regressed on the estimated factors and the other regressors to obtain the estimator of $\beta$ and $\gamma$. This second-step estimator equals (for simplicity assume there is no $Z$ )

$$
    \begin{aligned}
    \widehat{\beta} & =\left(\sum _ {i=1}^{n} \widehat{F} _ {i} \widehat{F} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \widehat{F} _ {i} Y _ {i}\right) \cr
    & =\left(\widehat{𝑫}^{-1} \widehat{\Lambda}^{\prime} \frac{1}{n} \sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime} \widehat{\Lambda} \widehat{𝑫}^{-1}\right)^{-1}\left(\widehat{𝑫}^{-1} \widehat{\Lambda}^{\prime} \frac{1}{n} \sum _ {i=1}^{n} X _ {i} Y _ {i}\right) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $\widehat{𝑫} \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(\widehat{\Sigma}) \ge r$) in the first step and full column rank $\mathop{\mathrm{rank}}\nolimits([\widehat{𝑭}, 𝒁]) = r + \ell$ ($n \ge r + \ell$) in the second step. Note two algebraic identities: (1) when $\widehat{\Lambda} = \widehat{𝑯}\widehat{𝑫}^{1/2}$ and $\widehat{𝑫}$ are computed by `Theorem 11.9` on the same centered sample $(X _ {1}, \dots, X _ {n})$, $n^{-1}\sum _ {i=1}^{n}\widehat{F} _ {i}\widehat{F} _ {i}^{\prime} = \widehat{𝑫}^{-1}\widehat{\Lambda}^{\prime}\widehat{\Sigma}\widehat{\Lambda}\widehat{𝑫}^{-1} = 𝑰 _ {r}$ identically, simplifying the $\text{no-}Z$ estimator to $\widehat{\beta} = \widehat{𝑫}^{-1}\widehat{\Lambda}^{\prime}\bigl(\frac{1}{n}\sum _ {i=1}^{n}X _ {i}Y _ {i}\bigr)$; and (2) in Footnote 2, replacing $\widehat{F} _ {i}$ by any nonsingular linear transformation $\widetilde{F} _ {i} = 𝑨\widehat{F} _ {i}$ ($\det 𝑨 \ne 0$, such as unscaled principal components $\widehat{𝑯}^{\prime}X _ {i} = \widehat{𝑫}^{1/2}\widehat{F} _ {i}$) preserves $\mathop{\mathrm{col}}\nolimits(\widetilde{𝑭}) = \mathop{\mathrm{col}}\nolimits(\widehat{𝑭})$ and hence leaves the residual maker $𝑴 _ {\widehat{𝑭}}$ and the FWL subvector $\widehat{\gamma} = (𝒁^{\prime}𝑴 _ {\widehat{𝑭}}𝒁)^{-1}𝒁^{\prime}𝑴 _ {\widehat{𝑭}}𝒚$ (`Theorem 3.5`) algebraically unchanged.

**Note.** In the principal-components first step (Theorem 11.9), Lambda_hat = H_hat D_hat^{1/2} so F_hat_i = D_hat^{-1} Lambda_hat' X_i. Footnote 2 notes that unscaled principal components yield identical estimates gamma_hat on Z if beta_hat is not reported. In Stata, estimation uses `factor`, `predict`, and OLS regression on the predicted factors. Section 11.16 Factor-Augmented Regression. Source passage: Ch_11/Ch_11.md, lines 1054-1061; manuscript p. 328.
