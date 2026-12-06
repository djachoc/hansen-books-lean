[Probability and Statistics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.7 Normal)

**Depends on:** Definition (16.7 proportionality to a density), Exercise 16.1

**Statement.**
**Example**: Normal

$$
    \begin{aligned}
    \mathrm{N}\left(\mu _ {1}, 1 / \nu _ {1}\right) \times \mathrm{N}\left(\mu _ {2}, 1 / \nu _ {2}\right)
    & \propto \mathrm{N}(\bar{\mu}, 1 / \bar{\nu}) \cr
    \bar{\mu}
    & =\frac{\nu _ {1} \mu _ {1}+\nu _ {2} \mu _ {2}}{\nu _ {1}+\nu _ {2}} \cr
    \bar{\nu} & =\nu _ {1}+\nu _ {2} .
    \end{aligned}
    \qquad (16.1)
$$

Here we have parameterized the normal distribution in terms of the precision $\nu=1 / \sigma^{2}$ rather than the variance. This is commonly done in Bayesian analysis for algebraic convenience. The derivation of this result is algebraic. See Exercise 16.1.

**Note (addendum).** Mathematical completion (omitted proof of (16.1) and multivariate Woodbury precision-matrix extension): Assume $\mu _ {1}, \mu _ {2} \in ℝ$ and strictly positive precisions $\nu _ {1}, \nu _ {2} \gt 0$, so $\bar{\nu} = \nu _ {1} + \nu _ {2} \gt 0$. Completing the square in $x \in ℝ$ gives $\nu _ {1}(x - \mu _ {1})^{2} + \nu _ {2}(x - \mu _ {2})^{2} = \bar{\nu}x^{2} - 2(\nu _ {1}\mu _ {1} + \nu _ {2}\mu _ {2})x + \nu _ {1}\mu _ {1}^{2} + \nu _ {2}\mu _ {2}^{2} = \bar{\nu}(x - \bar{\mu})^{2} + \frac{\nu _ {1}\nu _ {2}}{\bar{\nu}}(\mu _ {1} - \mu _ {2})^{2}$; multiplying by $-1/2$ and exponentiating yields the exact identity $\sqrt{\frac{\nu _ {1}}{2\pi}}e^{-\nu _ {1}(x-\mu _ {1})^{2}/2}\sqrt{\frac{\nu _ {2}}{2\pi}}e^{-\nu _ {2}(x-\mu _ {2})^{2}/2} = \sqrt{\frac{\nu _ {1}\nu _ {2}}{2\pi\bar{\nu}}}\exp(-\frac{\nu _ {1}\nu _ {2}}{2\bar{\nu}}(\mu _ {1}-\mu _ {2})^{2}) \cdot \sqrt{\frac{\bar{\nu}}{2\pi}}e^{-\bar{\nu}(x-\bar{\mu})^{2}/2}$, whose prefactor is strictly positive and independent of $x$. More generally, on $ℝ^{k}$ with symmetric positive definite covariance matrices $\boldsymbol{\Sigma} _ {1}, \boldsymbol{\Sigma} _ {2} \gt 0$ and precision matrices $\boldsymbol{\Lambda} _ {i} = \boldsymbol{\Sigma} _ {i}^{-1} \gt 0$ ($i = 1, 2$), Horn and Johnson (2012, Observation 7.1.3) and Horn and Johnson (2012, Corollary 7.1.7) guarantee that $\bar{\boldsymbol{\Lambda}} := \boldsymbol{\Lambda} _ {1} + \boldsymbol{\Lambda} _ {2} \gt 0$ and $\boldsymbol{\Sigma} _ {1} + \boldsymbol{\Sigma} _ {2} \gt 0$ are symmetric positive definite and invertible, and the Sherman-Morrison-Woodbury identity (Horn and Johnson (2012, Section 0.7.4); companion `hansen_2022_econometrics :: Result (A.6 Woodbury matrix identity)`) gives $\bar{\boldsymbol{\Lambda}}^{-1} = (\boldsymbol{\Sigma} _ {1}^{-1} + \boldsymbol{\Sigma} _ {2}^{-1})^{-1} = \boldsymbol{\Sigma} _ {1} - \boldsymbol{\Sigma} _ {1}(\boldsymbol{\Sigma} _ {1} + \boldsymbol{\Sigma} _ {2})^{-1}\boldsymbol{\Sigma} _ {1} = \boldsymbol{\Sigma} _ {1}(\boldsymbol{\Sigma} _ {1} + \boldsymbol{\Sigma} _ {2})^{-1}\boldsymbol{\Sigma} _ {2}$. Setting $\bar{\mu} := \bar{\boldsymbol{\Lambda}}^{-1}(\boldsymbol{\Lambda} _ {1}\mu _ {1} + \boldsymbol{\Lambda} _ {2}\mu _ {2}) = \mu _ {1} + \boldsymbol{\Sigma} _ {1}(\boldsymbol{\Sigma} _ {1} + \boldsymbol{\Sigma} _ {2})^{-1}(\mu _ {2} - \mu _ {1})$, expanding the quadratic form gives $(x - \mu _ {1})^{\prime}\boldsymbol{\Lambda} _ {1}(x - \mu _ {1}) + (x - \mu _ {2})^{\prime}\boldsymbol{\Lambda} _ {2}(x - \mu _ {2}) = (x - \bar{\mu})^{\prime}\bar{\boldsymbol{\Lambda}}(x - \bar{\mu}) + (\mu _ {1} - \mu _ {2})^{\prime}(\boldsymbol{\Sigma} _ {1} + \boldsymbol{\Sigma} _ {2})^{-1}(\mu _ {1} - \mu _ {2})$ and $\det(\boldsymbol{\Lambda} _ {1})\det(\boldsymbol{\Lambda} _ {2})/\det(\bar{\boldsymbol{\Lambda}}) = \det((\boldsymbol{\Sigma} _ {1} + \boldsymbol{\Sigma} _ {2})^{-1})$, proving $\mathrm{N}(\mu _ {1}, \boldsymbol{\Lambda} _ {1}^{-1}) \times \mathrm{N}(\mu _ {2}, \boldsymbol{\Lambda} _ {2}^{-1}) = \phi _ {k}(\mu _ {1} - \mu _ {2}; 0, \boldsymbol{\Sigma} _ {1} + \boldsymbol{\Sigma} _ {2}) \cdot \mathrm{N}(\bar{\mu}, \bar{\boldsymbol{\Lambda}}^{-1})$.

**Note.** The book defers the derivation to Exercise 16.1, which is marked UNVERIFIED (an exercise posed without a solution). Section 16.7 Conjugate Prior. Source passage: Ch_16/Ch_16.md, lines 242-255; manuscript p. 322.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
