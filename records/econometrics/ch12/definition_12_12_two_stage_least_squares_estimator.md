[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition (12.12 two-stage least squares estimator)

**Depends on:** Definition (12.5 included and excluded exogenous variables and identification order), Definition (12.7 linear reduced form and least squares estimators), Definition (12.9 instrumental variables and indirect least squares estimators)

**Statement.**
Suppose that $\bar{\Gamma}$ were known. Then we would estimate $\beta$ by least squares of $Y _ {1}$ on $W=\bar{\Gamma}^{\prime} Z$

$$
    \widehat{\beta}=\left(𝑾^{\prime} 𝑾\right)^{-1}\left(𝑾^{\prime} 𝒀\right)=\left(\bar{\Gamma}^{\prime} 𝒁^{\prime} 𝒁 \bar{\Gamma}\right)^{-1}\left(\bar{\Gamma}^{\prime} 𝒁^{\prime} 𝒀 _ {1}\right) .
$$

While this is infeasible we can estimate $\bar{\Gamma}$ from the reduced form regression. Replacing $\bar{\Gamma}$ with its estimator $\widehat{\Gamma}=\left(𝒁^{\prime} 𝒁\right)^{-1}\left(𝒁^{\prime} 𝑿\right)$ we obtain

$$
    \begin{aligned}
    \widehat{\beta} _ {2 \mathrm{sls}} & =\left(\widehat{\Gamma}^{\prime} 𝒁^{\prime} 𝒁 \widehat{\Gamma}\right)^{-1}\left(\widehat{\Gamma}^{\prime} 𝒁^{\prime} 𝒀 _ {1}\right) \cr
    & =\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1} \cr
    & =\left(𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝑿\right)^{-1} 𝑿^{\prime} 𝒁\left(𝒁^{\prime} 𝒁\right)^{-1} 𝒁^{\prime} 𝒀 _ {1} . \qquad (12.29)
    \end{aligned}
$$

This is called the **two-stage-least squares (2SLS)** estimator. It was originally proposed by Theil (1953) and Basmann (1957) and is a standard estimator for linear equations with instruments.

**Note (addendum).** Mathematical completion: In the first sentence of the motivation, note that $𝑾^{\prime}𝒀$ denotes $𝑾^{\prime}𝒀 _ {1}$, and in the second paragraph $\widehat{\Gamma} = (𝒁^{\prime}𝒁)^{-1}(𝒁^{\prime}𝑿) \in ℝ^{\ell \times k}$ denotes the full reduced-form OLS matrix $\widehat{\bar{\Gamma}}$ for all $k$ regressors $X = (Z _ {1}^{\prime}, Y _ {2}^{\prime})^{\prime}$ (rather than the $\ell \times k _ {2}$ submatrix $\widehat{\Gamma}$ in (12.18)). Finite-sample existence and uniqueness of $\widehat{\beta} _ {2\mathrm{sls}}$ in (12.29) hold if and only if $𝒁^{\prime}𝒁 \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝒁) = \ell$) and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$ (requiring $n \ge \ell \ge k$): indeed, under $𝒁^{\prime}𝒁 \gt 0$, $(𝒁^{\prime}𝒁)^{-1} \gt 0$ (`Result (A.6 basic properties of matrix inverses)`), so by `Theorem A.4` the $k \times k$ symmetric matrix $𝑿^{\prime}𝒁(𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}𝑿$ is positive definite (and hence invertible) if and only if $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$. Equivalently (`Theorem 13.1`, `Definition 13.1`), $\widehat{\beta} _ {2\mathrm{sls}}$ is the unique global minimizer over $b \in ℝ^{k}$ of the quadratic linear-GMM criterion $J _ {2\mathrm{sls}}(b) := (𝒀 _ {1} - 𝑿b)^{\prime}𝒁(𝒁^{\prime}𝒁)^{-1}𝒁^{\prime}(𝒀 _ {1} - 𝑿b)$, and is invariant to any nonsingular transformation $𝒁 \mapsto 𝒁𝑪$ ($𝑪 \in \mathrm{GL} _ {\ell}(ℝ){}$).

**Note.** Defines the 2SLS estimator $\widehat{\beta} _ {2\mathrm{sls}}$ in (12.29) for $\ell \geq k$ using estimated optimal instruments $\widehat{𝑾} = 𝒁\widehat{\bar{\Gamma}}$. Section 12.12 Two-Stage Least Squares. Source passage: Ch_12/Ch_12.md, lines 665-681; manuscript p. 345.

**Note (references).** (1) Basmann, Robert L. (1957): “A generalized classical method of linear estimation of coefficients in a structural equation,” *Econometrica,* 25, 77-83. · [DOI 10.2307/1907743](https://doi.org/10.2307/1907743) (2) Theil, Henri (1953): “Repeated least squares applied to complete equation systems,” The Hague, Central Planning Bureau, mimeo.
