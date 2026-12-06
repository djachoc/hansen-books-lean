[Econometrics: records](../README.md) / [`ch25`](README.md)

### Definition (25.3 logit model)

**Depends on:** Definition (25.3 binary choice index model)

**Statement.**
**Logit Model**: $P(x)=\Lambda\left(x^{\prime} \beta\right)$ where $\Lambda(u)=(1+\exp (-u))^{-1}$ is the logistic distribution function. This is an alternative workhorse model for binary choice analysis. The logistic and normal distribution functions (appropriately scaled) have similar shapes so the probit and logit models typically produce similar estimates for the response probabilities and marginal effects. One advantage of the logit model is that the distribution function is available in closed form which speeds computation.

**Note (addendum).** Mathematical completion: The logistic distribution function $\Lambda(u) = (1 + e^{-u})^{-1}$ (`hansen_2022_probabilitystatistics :: Definition (3.15 logistic distribution)`) is a $C^{\infty}$ strictly increasing diffeomorphism from $ℝ$ onto $(0, 1)$ with closed-form log-odds inverse $\Lambda^{-1}(p) = \log(p/(1 - p))$ for $p \in (0, 1)$ (so $\log(P(x)/(1 - P(x))) = x^{\prime}\beta$ is affine in $x$), symmetry $\Lambda(-u) = (1 + e^{u})^{-1} = e^{-u}/(1 + e^{-u}) = 1 - \Lambda(u)$, strictly positive density $\Lambda^{\prime}(u) = \Lambda(u)(1 - \Lambda(u)) \in (0, 1/4]$, mean ${0}$, and variance $\pi^{2}/3$ (`hansen_2022_probabilitystatistics :: Result (3.15 logistic moments)`).

**Note.** Section 25.3 Models for the Response Probability. Source passage: Ch_25/Ch_25.md, lines 88-88; manuscript p. 813.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
