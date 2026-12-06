[Econometrics: records](../README.md) / [`ch03`](README.md)

### Definition (3.8 fitted value and residual)

**Depends on:** Definition 3.1

**Statement.**
As a by-product of estimation we define the **fitted value** $\widehat{Y} _ {i}=X _ {i}^{\prime} \widehat{\beta}$ and the **residual**

$$
    \widehat{e} _ {i}=Y _ {i}-\widehat{Y} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} . \qquad (3.14)
$$

Sometimes $\widehat{Y} _ {i}$ is called the predicted value but this is a misleading label. The fitted value $\widehat{Y} _ {i}$ is a function of the entire sample including $Y _ {i}$, and thus cannot be interpreted as a valid prediction of $Y _ {i}$. It is thus more accurate to describe $\widehat{Y} _ {i}$ as a *fitted* rather than a *predicted* value.

Note that $Y _ {i}=\widehat{Y} _ {i}+\widehat{e} _ {i}$ and

$$
    Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{e} _ {i} . \qquad (3.15)
$$

We make a distinction between the **error** $e _ {i}$ and the **residual** $\widehat{e} _ {i}$. The error $e _ {i}$ is unobservable while the residual $\widehat{e} _ {i}$ is an estimator. These two variables are frequently mislabeled which can cause confusion.

**Note (addendum).** Mathematical completion: Even when $\mathop{\mathrm{rank}}\nolimits(𝑿) \lt k$ so the least squares minimizer $\widehat{\beta} \in \mathop{\mathrm{argmin}}\nolimits _ {b \in ℝ^{k}} \widehat{S}(b)$ is non-unique, the fitted values $\widehat{Y} _ {i} = X _ {i}^{\prime}\widehat{\beta} = (𝑿𝑿^{-}𝒀) _ {i}$ and residuals $\widehat{e} _ {i} = Y _ {i} - \widehat{Y} _ {i}$ in (3.14)–(3.15) are **uniquely determined** across all normal-equation solutions $\widehat{\beta}$, because $𝑿^{\prime}𝑿(b _ {1} - b _ {2}) = 𝟎 _ {k} \implies \Vert 𝑿(b _ {1} - b _ {2})\Vert _ {2}^{2} = 0 \implies 𝑿b _ {1} = 𝑿b _ {2}$ (`Theorem 3.1`; Magnus and Neudecker (2019, Theorem 2.6)). Under full column rank $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, the exact sensitivity of $\widehat{Y} _ {i}$ to observation $Y _ {i}$ is $\frac{\partial \widehat{Y} _ {i}}{\partial Y _ {i}} = X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i} = h _ {ii} \ge 0$ (which is $\ge 1/n \gt 0$ whenever $𝑿$ contains an intercept, `Theorem 3.6`), formalizing why $\widehat{Y} _ {i}$ depends on $Y _ {i}$.

**Note.** Section 3.8 Least Squares Residuals. Source passage: Ch_03/Ch_03.md, lines 348-362; manuscript p. 70.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
