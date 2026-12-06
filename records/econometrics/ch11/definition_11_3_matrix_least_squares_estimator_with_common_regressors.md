[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.3 matrix least squares estimator with common regressors)

**Depends on:** Definition (11.2 multivariate regression with common regressors), Definition (11.3 systems least squares estimator)

**Statement.**
In the case of common regressors, the least squares coefficients can be written as

$$
    \widehat{\beta} _ {j}=\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {j i}\right)
$$

and

$$
    \widehat{𝑩}=\left(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}, \cdots, \widehat{\beta} _ {m}\right)=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right) . \qquad (11.6)
$$

**Note (addendum).** Mathematical completion: Requires $𝑿^{\prime}𝑿 = \sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝑿) = k \le n$). Consistency between the matrix formula (11.6) and the stacked vector estimator $\widehat{\beta}$ follows from `Theorem A.7` part 9 (Magnus and Neudecker (2019, Theorem 2.2)): $\mathop{\mathrm{vec}}\nolimits(\widehat{𝑩}) = \mathop{\mathrm{vec}}\nolimits((𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀 _ {\mathrm{mat}}𝑰 _ {m}) = (𝑰 _ {m} \otimes (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime})\mathop{\mathrm{vec}}\nolimits(𝒀 _ {\mathrm{mat}}) = (\widehat{\beta} _ {1}^{\prime}, \dots, \widehat{\beta} _ {m}^{\prime})^{\prime} = \widehat{\beta}$, and the associated residual covariance estimator (11.5) simplifies to $\widehat{\Sigma} = \frac{1}{n}𝒀 _ {\mathrm{mat}}^{\prime}(𝑰 _ {n} - 𝑿(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime})𝒀 _ {\mathrm{mat}}$.

**Note.** Section 11.3 Least Squares Estimator. Source passage: Ch_11/Ch_11.md, lines 214-224; manuscript p. 310.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
