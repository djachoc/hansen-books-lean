[Econometrics: records](../README.md) / [`ch25`](README.md)

### Definition (25.3 probit model)

**Depends on:** Definition (25.3 binary choice index model)

**Statement.**
**Probit Model**: $P(x)=\Phi\left(x^{\prime} \beta\right)$ where $\Phi(u)$ is the standard normal distribution function. This is a traditional workhorse model for binary choice analysis. It is simple, easy to use, easy to interpret, and is based on the classical normal distribution.

**Note (addendum).** Mathematical completion: Here $\Phi(u) = \int _ {-\infty}^{u}\phi(t)\thinspace dt$ with $\phi(t) = (2\pi)^{-1/2}\exp(-t^{2}/2)$ (`hansen_2022_probabilitystatistics :: Definition (3.12 standard normal and scaled density notation)`) is a $C^{\infty}$ strictly increasing diffeomorphism from $ℝ$ onto the open interval $(0, 1)$, satisfying $\Phi^{\prime}(u) = \phi(u) \gt 0$, $\lim _ {u \to -\infty}\Phi(u) = 0$, $\lim _ {u \to +\infty}\Phi(u) = 1$, and $\Phi(-u) = 1 - \Phi(u)$ for all $u \in ℝ$; hence $0 \lt \Phi(x^{\prime}\beta) \lt 1$ strictly for every $x, \beta \in ℝ^{k}$.

**Note.** Section 25.3 Models for the Response Probability. Source passage: Ch_25/Ch_25.md, lines 86-86; manuscript p. 813.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
