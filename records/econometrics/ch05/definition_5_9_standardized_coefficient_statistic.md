[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.9 standardized coefficient statistic)

**Depends on:** Definition (5.5 normal regression model)

**Statement.**
An alternative way of writing (5.7) is

$$
    \frac{\widehat{\beta} _ {j}-\beta _ {j}}{\sqrt{\sigma^{2}\left[\left(𝑿^{\prime} 𝑿\right)^{-1}\right] _ {j j}}} \sim \mathrm{\nobreakspace N}(0,1) .
$$

This is sometimes called a **standardized** statistic as the distribution is the standard normal.

**Referenced equations:**

$$
    \widehat{\beta} _ {j} \mid 𝑿 \sim \mathrm{N}\left(\beta _ {j}, \sigma^{2}\left[\left(𝑿^{\prime} 𝑿\right)^{-1}\right] _ {j j}\right) . \qquad (5.7)
$$

**Note (addendum).** Mathematical completion: Requires $\sigma^{2} \gt 0$ and $𝑿'𝑿 \gt 0$ almost surely so that $\sigma^{2}[(𝑿'𝑿)^{-1}] _ {jj} \gt 0$ and division by zero is excluded. By `Result (5.6 conditional distribution of an OLS coefficient)` and `Theorem 5.2`, $Z _ {j} := (\widehat{\beta} _ {j} - \beta _ {j})/\sqrt{\sigma^{2}[(𝑿'𝑿)^{-1}] _ {jj}}$ satisfies $Z _ {j} \mid 𝑿 \sim \mathrm{N}(0, 1)$, and because $\mathrm{N}(0, 1)$ does not depend on $𝑿$, $ℙ(Z _ {j} \le z) = 𝔼[ℙ(Z _ {j} \le z \mid 𝑿)] = \Phi(z)$ shows $Z _ {j} \sim \mathrm{N}(0, 1)$ unconditionally and $Z _ {j} \perp 𝑿$ as well; note, however, that $Z _ {j}$ is an infeasible pivotal quantity rather than a pure sample statistic because it depends on the unknown parameters $\beta _ {j}$ and $\sigma^{2}$.

**Note.** Equation (5.7) supplies the distribution being standardized. Section 5.9 t-statistic. Source passage: Ch_05/Ch_05.md, lines 391-397; manuscript p. 146-147.
