[Econometrics: records](../README.md) / [`ch23`](README.md)

### Definition (23.5 estimated linearized regressor)

**Depends on:** Definition (23.3 nonlinear least squares estimator), Definition (23.4 linearized regressor and asymptotic variance matrices)

**Statement.**
The asymptotic covariance matrix $𝑽$ is estimated similarly to linear regression with the adjustment that we use an estimate of the linearized regressor $m _ {\theta i}$. This estimate is

$$
    \widehat{m} _ {\theta i}=m _ {\theta}\left(X _ {i}, \widehat{\theta}\right)=\frac{\partial}{\partial \theta} m\left(X _ {i}, \widehat{\theta}\right) .
$$

It is best if the derivative is calculated algebraically but a numerical derivative (a discrete derivative) can substitute.

**Note (addendum).** Mathematical completion: Well-posedness of $\widehat{m} _ {\theta i} = m _ {\theta}(X _ {i}, \widehat{\theta})$ requires $\widehat{\theta} \in 𝒩$ (the differentiability neighborhood of $\theta _ {0}$), an event of probability tending to ${1}$ whenever $\widehat{\theta} \xrightarrow{p} \theta _ {0} \in 𝒩$. When a forward numerical derivative $\widetilde{m} _ {\theta i, j}(\epsilon _ {n}) := \epsilon _ {n}^{-1}[m(X _ {i}, \widehat{\theta} + \epsilon _ {n}𝒆 _ {j}) - m(X _ {i}, \widehat{\theta})]$ ($j = 1, \dots, k$; `hansen_2022_probabilitystatistics :: Definition (12.2 numerical derivative)`) substitutes for $\widehat{m} _ {\theta i}$ under $m(X _ {i}, \cdot) \in C^{2}(\overline{B}(\theta _ {0}, r _ {0}))$ with $\sup _ {\theta \in \overline{B}(\theta _ {0}, r _ {0})}\Vert m _ {\theta\theta}(X _ {i}, \theta)\Vert \le M _ {2}(X _ {i}) \in L^{4}(P)$, Taylor's theorem gives $\Vert\widetilde{m} _ {\theta i}(\epsilon _ {n}) - \widehat{m} _ {\theta i}\Vert \le \frac{\sqrt{k}}{2}\vert\epsilon _ {n}\vert M _ {2}(X _ {i})$ whenever $\widehat{\theta}$ and $\widehat{\theta} + \epsilon _ {n}𝒆 _ {j}$ lie in $\overline{B}(\theta _ {0}, r _ {0})$, so any step size $\epsilon _ {n} \to 0$ in exact arithmetic (with floating-point step $\vert\epsilon _ {n}\vert \asymp u^{1/2}$ for forward differences or $u^{1/3}$ for centered differences under unit roundoff $u$) preserves consistency of $\widehat{𝑸}$ and $\widehat{\Omega}$.

**Note.** Section 23.5 Covariance Matrix Estimation. Source passage: Ch_23/Ch_23.md, lines 193-199; manuscript p. 778.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
