[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.9 t-ratio)

**Depends on:** Definition (5.9 standardized coefficient statistic)

**Statement.**
Now take the standardized statistic and replace the unknown variance $\sigma^{2}$ with its estimator $s^{2}$. We call this a **t-ratio** or **t-statistic**

$$
    T=\frac{\widehat{\beta} _ {j}-\beta _ {j}}{\sqrt{s^{2}\left[\left(𝑿^{\prime} 𝑿\right)^{-1}\right] _ {j j}}}=\frac{\widehat{\beta} _ {j}-\beta _ {j}}{s\left(\widehat{\beta} _ {j}\right)}
$$

where $s\left(\widehat{\beta} _ {j}\right)$ is the classical (homoskedastic) standard error for $\widehat{\beta} _ {j}$ from (4.42). We will sometimes write the t-statistic as $T\left(\beta _ {j}\right)$ to explicitly indicate its dependence on the parameter value $\beta _ {j}$, and sometimes will simplify notation and write the t-statistic as $T$ when the dependence is clear from the context.

**Referenced equations:**

$$
    s\left(\widehat{\beta} _ {j}\right)=s \sqrt{\left[\left(𝑿^{\prime} 𝑿\right)^{-1}\right] _ {j j}} . \qquad (4.42)
$$

**Note (addendum).** Mathematical completion: Well-posedness of $T(\beta _ {j})$ requires $n \gt k \ge 1$ (so $s^{2} = (n - k)^{-1}\widehat{𝒆}'\widehat{𝒆}$ is defined), $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (so $[(𝑿'𝑿)^{-1}] _ {jj} \gt 0$), and $s^{2} \gt 0$ so $s(\widehat{\beta} _ {j}) = s\sqrt{[(𝑿'𝑿)^{-1}] _ {jj}} \gt 0$. Under `Definition (5.5 normal regression model)` with $\sigma^{2} \gt 0$ and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$, `Theorem 5.7` gives $(n - k)s^{2}/\sigma^{2} \sim \chi _ {n-k}^{2}$, whose continuous density on $(0, \infty)$ ensures $ℙ(s^{2} \gt 0) = 1$, so $T(\beta _ {j})$ is almost surely finite and well-defined.

**Note.** Section 5.9 t-statistic. Source passage: Ch_05/Ch_05.md, lines 399-405; manuscript p. 147.
