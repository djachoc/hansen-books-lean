[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.10 Shibata FPE and GCV criteria)

**Depends on:** Definition (28.6 Mallows criterion)

**Statement.**
For the linear regression model many selection criteria have been introduced. However, many of these alternative criteria are quite similar to one another. In this section we review some of these connections. The following discussion is for the standard regression model $Y=X^{\prime} \beta+e$ with $n$ observations, $K$ estimated coefficients, and least squares variance estimator $\widehat{\sigma} _ {K}^{2}$.

Shibata (1980) proposed the criteria

$$
    \text { Shibata }=\widehat{\sigma} _ {K}^{2}\left(1+\frac{2 K}{n}\right)
$$

as an estimator of the MSFE. Recalling the Mallows criterion for regression (28.15) we see that $\text{Shibata} = C _ {p} / n$ if we replace the preliminary estimator $\widetilde{\sigma}^{2}$ with $\widehat{\sigma} _ {K}^{2}$. Thus the two are quite similar in practice.

Akaike (1969) proposed the Final Prediction Error Criteria

$$
    \mathrm{FPE}=\widehat{\sigma} _ {K}^{2}\left(\frac{1+K / n}{1-K / n}\right) .
$$

Craven and Wahba (1979) proposed Generalized Cross Validation

$$
    \mathrm{GCV}=\frac{n \widehat{\sigma} _ {K}^{2}}{(n-K)^{2}} .
$$

**Referenced equations:**

$$
    C _ {p}=n \widehat{\sigma}^{2}+2 K \widetilde{\sigma}^{2} . \qquad (28.15)
$$

**Note (addendum).** Mathematical completion: Well-posedness requires $1 \le K \lt n$ strictly (so $1 - K/n \gt 0$ in $\mathrm{FPE}$ and $(n - K)^{2} \gt 0$ in $\mathrm{GCV}$) and $\widehat{\sigma} _ {K}^{2} \gt 0$ when taking logarithms. Setting $x = K/n \in (0, 1)$, the exact algebraic remainders behind the text's first-order approximations are strictly positive: $\frac{1 + x}{1 - x} - (1 + 2x) = \frac{2x^{2}}{1 - x} \gt 0$ so $\mathrm{FPE} - \text{Shibata} = \widehat{\sigma} _ {K}^{2}\frac{2(K/n)^{2}}{1 - K/n} \gt 0$, and $(1 - x)^{-2} - (1 + 2x) = \frac{x^{2}(3 - 2x)}{(1 - x)^{2}} \gt 0$ so $n\thinspace\mathrm{GCV} - \text{Shibata} = \widehat{\sigma} _ {K}^{2}\frac{(K/n)^{2}(3 - 2K/n)}{(1 - K/n)^{2}} \gt 0$ (both criteria penalize large $K/n$ more heavily than Shibata (1980)). Likewise, $\log(1 + 2x) = 2x - 2x^{2} + O(x^{3})$ gives $n\log(\text{Shibata}) - (n\log\widehat{\sigma} _ {K}^{2} + 2K) = -2K^{2}/n + O(K^{3}/n^{2})$, which vanishes in levels iff $K^{2}/n \to 0$ (while the penalty ratio $\frac{n\log(1 + 2K/n)}{2K} \to 1$ holds whenever $K/n \to 0$). For general linear smoothers $\widehat{𝒎} = 𝑨𝒀$, Craven and Wahba (1979) define $\mathrm{GCV} = n^{-1}\widehat{𝒆}^{\prime}\widehat{𝒆}/(1 - n^{-1}\mathop{\mathrm{tr}}\nolimits(𝑨))^{2}$ (see Li and Racine (2007, Section 14.4)).

**Note.** Defines Shibata's (1980) criterion, Akaike's (1969) Final Prediction Error (FPE), and Craven and Wahba's (1979) Generalized Cross-Validation (GCV) for linear regression. Section 28.10 Many Selection Criteria are Similar. Source passage: Ch_28/Ch_28.md, lines 458-466, 476-480, 484-488; manuscript p. 881.

**Note (references).** (1) Akaike, Hirotugu (1969). “Fitting autoregressive models for prediction,” *Annals of the Institute of Statistical Mathematics*, 21, 243-247. · [DOI 10.1007/bf02532251](https://doi.org/10.1007/bf02532251) (2) Craven, Peter and Grace Wahba (1979): “Smoothing noisy data with spline functions: Estimating the correct degree of smoothing by the method of generalized cross-validation”, *Numerische Mathematik*, 31, 377-403. · [DOI 10.1007/bf01404567](https://doi.org/10.1007/bf01404567) (3) Li, Qi and Jeffrey Scott Racine (2007): *Nonparametric Econometrics: Theory and Practice*, Princeton University Press. · [ISBN 978-0-691-12161-1](https://press.princeton.edu/books/hardcover/9780691121611/nonparametric-econometrics) (4) Shibata, Ritei (1980): “Asymptotically efficient selection of the order of the model for estimating parameters of a linear process,” *The Annals of Statistics*, 8, 147-164. · [DOI 10.1214/aos/1176344897](https://doi.org/10.1214/aos/1176344897)
