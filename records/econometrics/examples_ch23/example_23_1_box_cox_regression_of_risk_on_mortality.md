[Econometrics: records](../README.md) / [`examples_ch23`](README.md)

### Example (23.1 Box-Cox regression of risk on mortality)

**Depends on:** Definition (23.1 Box-Cox regression model)

**Statement.**
To illustrate we revisit the reduced form regression (12.87) of *risk* on $\log(\mathit{mortality})$ from Acemoglu, Johnson, and Robinson (2001). A reasonable question is why the authors specified the equation as a regression on $\log(\mathit{mortality})$ rather than on *mortality*. The Box-Cox regression model allows both as special cases, and equals

$$
    \mathit{risk}=\beta _ {0}+\beta _ {1} \mathit{mortality}^{(\lambda)}+e . \qquad (23.2)
$$

**Referenced equations:**

$$
    \mathit{risk}=\underset{(0.13)}{-0.61} \nobreakspace\log (\mathit{mortality})+\widehat{u} . \qquad (12.87)
$$

**Note (addendum).** Mathematical completion: Requires $\mathit{mortality} \gt 0$ a.s. Note how $\lambda$ reparameterizes the intercept and slope scale relative to linear and log regressions: at $\lambda = 0$, $\mathit{mortality}^{(0)} = \log(\mathit{mortality})$ gives $\beta _ {0} + \beta _ {1}\log(\mathit{mortality})$ directly (whereas (12.87) reports the demeaned slope without the intercept), while at $\lambda = 1$, $\mathit{mortality}^{(1)} = \mathit{mortality} - 1$ gives $(\beta _ {0} - \beta _ {1}) + \beta _ {1}\thinspace\mathit{mortality}$, shifting the intercept by $-\beta _ {1}$. More generally, for ${\lambda \ne 0}$, $\beta _ {0} + \beta _ {1}\mathit{mortality}^{(\lambda)} = (\beta _ {0} - \beta _ {1}/\lambda) + (\beta _ {1}/\lambda)\thinspace\mathit{mortality}^{\lambda}$: when ${\lambda \lt 0}$ and $\mathit{mortality} \gg 1$, $\mathit{mortality}^{\lambda}$ is small so $\mathit{mortality}^{(\lambda)} \approx -1/\lambda$ has low variance and is strongly collinear with the intercept, inflating the separate standard errors of $\widehat{\beta} _ {0}$ and $\widehat{\beta} _ {1}$ even when the marginal effect $\frac{\partial}{\partial x}m(x, \theta) = \beta _ {1}x^{\lambda - 1}$ is well determined.

**Note.** Section 23.1 Introduction. Source passage: Ch_23/Ch_23.md, lines 36-40; manuscript p. 772.

**Note (references).** (1) Acemoglu, Daron, Simon Johnson, James A. Robinson (2001): “The Colonial Origins of Comparative Development: An Empirical Investigation,” *American Economic Review*, 91, 1369-1401. · [DOI 10.1257/aer.91.5.1369](https://doi.org/10.1257/aer.91.5.1369)
