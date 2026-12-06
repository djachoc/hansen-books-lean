[Probability and Statistics: records](../README.md) / [`ch15`](README.md)

### Definition (15.3 Stein-Rule estimators)

**Depends on:** Definition (15.3 plug-in shrinkage weight)

**Statement.**
Replacing the numerator $K$ with a free parameter $c$ (which we call the **shrinkage coefficient**) we obtain a feasible shrinkage estimator

$$
    \widetilde{\theta}=\left(1-\frac{c}{\widehat{\theta}^{\prime} 𝑽^{-1} \widehat{\theta}}\right) \widehat{\theta} . \qquad (15.5)
$$

This class of estimators are known as **Stein-Rule estimators**.

**Note (addendum).** Mathematical completion: Requires $𝑽 \gt 0$ and $\widehat{\theta} \ne 0$ so that $\widehat{\theta}^{\prime}𝑽^{-1}\widehat{\theta} \gt 0$ (Horn and Johnson (2012, Observation 7.1.6)); whenever $\widehat{\theta}$ has an absolutely continuous law on $ℝ^{K}$ (in particular under $\widehat{\theta} \sim \mathrm{N}(\theta, 𝑽)$ with $𝑽 \gt 0$, `Theorem 5.11`), $ℙ[\widehat{\theta} = 0] = 0$, so (15.5) is defined almost everywhere and in total-function formalizations may be set to ${0}$ at $\widehat{\theta} = 0$ without affecting Borel measurability or any moment (Stein (1956); James and Stein (1961); Tsybakov (2009, Section 3.4.1); companion `hansen_2022_econometrics :: Definition (28.19 Stein-Rule estimator)`). Shrinking towards a non-zero prior target $\theta _ {0} \in ℝ^{K}$ replaces $\widehat{\theta}$ by $\widehat{\theta} - \theta _ {0}$ in the shrinkage term, and shrinking towards linear restrictions $𝑹^{\prime}\theta = 𝒓$ is developed in `hansen_2022_econometrics :: Definition (28.23 restricted James-Stein shrinkage estimator)`.

**Note.** Section 15.3 Shrinkage. Source passage: Ch_15/Ch_15.md, lines 112-118; manuscript p. 307.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (3) James, W. and Charles M. Stein (1961): “Estimation with quadratic loss,” *Proceedings of the Fourth Berkeley Symposium on Mathematical Statistics and Probability*, 1, 361-380. · [Reprint DOI 10.1007/978-1-4612-0919-5_30](https://doi.org/10.1007/978-1-4612-0919-5_30) (4) Stein, Charles (1956): “Inadmissibility of the usual estimator for the mean of a multivariate normal distribution,” in *Proceedings of the Third Berkeley Symposium on Mathematical Statistics and Probability*, *Volume 1: Contributions to the Theory of Statistics*, Jerzy Neyman (editor), 197-206. University of California Press. · [DOI 10.1525/9780520313880-018](https://doi.org/10.1525/9780520313880-018) (5) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)
