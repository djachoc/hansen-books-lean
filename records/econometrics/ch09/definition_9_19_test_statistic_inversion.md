[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.19 test statistic inversion)

**Depends on:** Definition (9.2 acceptance and rejection regions), Definition (9.2 absolute t-statistic)

**Statement.**
There is a close relationship between hypothesis tests and confidence intervals. We observed in Section 7.13 that the standard 95\% asymptotic confidence interval for a parameter $\theta$ is

$$
    \widehat{C}=[\widehat{\theta}-1.96 \times s(\widehat{\theta}), \quad \widehat{\theta}+1.96 \times s(\widehat{\theta})]=\lbrace\theta:\vert T(\theta)\vert \leq 1.96\rbrace . \qquad (9.16)
$$

That is, we can describe $\widehat{C}$ as "The point estimate plus or minus 2 standard errors" or "The set of parameter values not rejected by a two-sided t-test." The second definition, known as **test statistic inversion**, is a general method for finding confidence intervals, and typically produces confidence intervals with excellent properties.

Given a test statistic $T(\theta)$ and critical value $c$, the acceptance region "Accept if $T(\theta) \leq c$ " is identical to the confidence interval $\widehat{C}=\lbrace\theta: T(\theta) \leq c\rbrace$.

**Note (addendum).** Mathematical completion: For a general parameterized test statistic $\theta \mapsto T(\theta)$ on $\Theta \subseteq ℝ^{q}$, the inverted set $\widehat{C} = \lbrace\theta \in \Theta : T(\theta) \le c\rbrace$ is a **confidence set** (`Definition (7.13 set estimator)`, `hansen_2022_probabilitystatistics :: Definition (14.8 test inversion)`) that is an interval as in (9.16) when $T(\theta) = \vert\widehat{\theta} - \theta\vert/s(\widehat{\theta})$ has $\theta$-free denominator $s(\widehat{\theta}) \gt 0$, a compact ellipsoid when $T(\theta) = W(\theta)$ is a linear Wald statistic with $\widehat{𝑽} _ {\widehat{\theta}} \gt 0$, and potentially disconnected, unbounded, all of $\Theta$, or empty when the denominator or Jacobian varies with $\theta$ (`Example (9.19 confidence set for a ratio)`); indeed, whenever the denominator of a ratio parameter can be arbitrarily close to zero across $𝒫$, *every* confidence set with uniform coverage $1 - \alpha \gt 0$ must have infinite Lebesgue measure with positive probability (Gleser and Hwang (1987, Theorem 1); Dufour (1997, Theorem 3.1)).

**Note.** Section 9.19 Confidence Intervals by Test Inversion. Source passage: Ch_09/Ch_09.md, lines 811-819; manuscript p. 243.

**Note (references).** (1) Dufour, Jean-Marie (1997): “Some impossibility theorems in econometrics with applications to structural and dynamic models,” *Econometrica*, 65, 1365-1387. · [DOI 10.2307/2171740](https://doi.org/10.2307/2171740) (2) Gleser, Leon Jay and Jiunn Tzon Hwang (1987): “The nonexistence of 100(1 − α)% confidence sets of finite expected diameter in errors-in-variables and related models,” *The Annals of Statistics*, 15, 1351-1362. · [DOI 10.1214/aos/1176350597](https://doi.org/10.1214/aos/1176350597) (3) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
