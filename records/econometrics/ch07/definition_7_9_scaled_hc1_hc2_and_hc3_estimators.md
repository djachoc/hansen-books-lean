[Econometrics: records](../README.md) / [`ch07`](README.md)

### Definition (7.9 scaled HC1 HC2 and HC3 estimators)

**Depends on:** Definition (7.7 HC0 asymptotic covariance estimator)

**Statement.**
To do so we introduce their scaled versions, e.g. $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 1}=n \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 1}, \widehat{𝑽} _ {\beta}^{\mathrm{HC} 2}=n \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 2}$, and $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 3}=n \widehat{𝑽} _ {\widehat{\beta}}^{\mathrm{HC} 3}$. These are (alternative) estimators of the asymptotic covariance matrix $𝑽 _ {\beta}$.

The alternative estimators $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 2}$ and $\widehat{𝑽} _ {\beta}^{\mathrm{HC} 3}$ take the form (7.19) but with $\widehat{\Omega}$ replaced by

$$
    \widetilde{\Omega}=\frac{1}{n} \sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-2} X _ {i} X _ {i}^{\prime} \widehat{e} _ {i}^{2}
$$

and

$$
    \bar{\Omega}=\frac{1}{n} \sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-1} X _ {i} X _ {i}^{\prime} \widehat{e} _ {i}^{2},
$$

respectively.

**Referenced equations:**

$$
    \widehat{𝑽} _ {\beta}^{\mathrm{HC} 0}=\widehat{𝑸} _ {X X}^{-1} \widehat{\Omega} \widehat{𝑸} _ {X X}^{-1} . \qquad (7.19)
$$

**Note (printed slip).** The text says that V̂\_β^HC2 and V̂\_β^HC3 take the form (7.19) with Ω̂ replaced by Ω̃, which has weights (1 − h_ii)⁻², and by Ω̄, which has weights (1 − h_ii)⁻¹, 'respectively'. The order is reversed. By (4.38) and (4.39) in Section 4.14, HC2 uses the weights (1 − h_ii)⁻¹, so it corresponds to Ω̄, and HC3 uses the weights (1 − h_ii)⁻², so it corresponds to Ω̃.

**Note (addendum).** Mathematical completion: Finite-sample well-posedness requires $n \gt k$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ for $\widehat{𝑽} _ {\beta}^{\mathrm{HC1}} = \frac{n}{n-k}\widehat{𝑽} _ {\beta}^{\mathrm{HC0}}$, and additionally $\max _ {1 \le i \le n} h _ {ii} \lt 1$ for $\bar{\Omega}$ (HC2, Horn, Horn, and Duncan (1975)) and $\widetilde{\Omega}$ (HC3, MacKinnon and White (1985)): even when $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ and $n \gt k$, an observation can have $h _ {i i} = 1$ (e.g., a singleton dummy $D _ {j} = \mathbb{1}\lbrace j = i\rbrace$, which forces $\widehat{e} _ {i} = 0$ and leaves $(1 - h _ {ii})^{-1}\widehat{e} _ {i}^{2} = 0/0$ undefined), though $ℙ(\max _ {1 \le i \le n} h _ {ii} \lt 1) \to 1$ under `Assumption 7.1` by `Theorem 7.17`. On $\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿) = k,\thinspace \max _ {1 \le i \le n} h _ {ii} \lt 1\rbrace$, $0 \le h _ {ii} \lt 1$ implies $1 \le (1 - h _ {ii})^{-1} \le (1 - h _ {ii})^{-2}$ and hence the exact Loewner ordering $0 \le \widehat{𝑽} _ {\beta}^{\mathrm{HC0}} \le \widehat{𝑽} _ {\beta}^{\mathrm{HC2}} \le \widehat{𝑽} _ {\beta}^{\mathrm{HC3}}$.

**Note.** Section 4.14 gives the underlying finite-sample estimators. Leverage values are the diagonal elements of the projection matrix, recalled in Section 7.21. Section 7.9 Alternative Covariance Matrix Estimators. Source passage: Ch_07/Ch_07.md, lines 569-569, 579-591; manuscript p. 173-174.

**Note (references).** (1) Horn, S. D., R. A. Horn, and D. B. Duncan. (1975): “Estimating heteroscedastic variances in linear model,” *Journal of the American Statistical Association*, 70, 380-385. · [DOI 10.1080/01621459.1975.10479877](https://doi.org/10.1080/01621459.1975.10479877) (2) MacKinnon, James G. and Halbert White (1985): “Some heteroskedasticity-consistent covariance matrix estimators with improved finite sample properties,” *Journal of Econometrics*, 29, 305-325. · [DOI 10.1016/0304-4076(85)90158-7](https://doi.org/10.1016/0304-4076%2885%2990158-7)
