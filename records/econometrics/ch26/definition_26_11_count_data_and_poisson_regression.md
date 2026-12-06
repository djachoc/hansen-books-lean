[Econometrics: records](../README.md) / [`ch26`](README.md)

### Definition (26.11 count data and Poisson regression)

**Depends on:** none

**Statement.**
**Count data** refers to situations where the dependent variable is the number of "events" recorded as positive integers $Y \in\lbrace0,1,2, \ldots\rbrace$. Examples include the number of doctor visits, the number of accidents, the number of patent registrations, the number of absences, or the number of bank failures. Count data models are typically employed in contexts where the counts are small integers.

A count data model specifies the response probabilities $P _ {j}(x)=ℙ[Y=j \mid x]$ for $j=0,1,2, \ldots$, with the property $\sum _ {j=0}^{\infty} P _ {j}(x)=1$.

The baseline model is **Poisson regression**. This model specifies that $Y$ is conditionally Poisson distributed with a Poisson parameter $\lambda$ written as an exponential link of a linear function of the regressors. The exponential link is used to ensure that the Poisson parameter is strictly positive. This model is

$$
    \begin{aligned}
    P _ {j}(x) & =\frac{\exp (-\lambda(x)) \lambda(x)^{j}}{j!} \cr
    \lambda(x) & =\exp \left(x^{\prime} \beta\right) .
    \end{aligned}
$$

The Poisson distribution has the property that its mean and variance equal the Poisson parameter $\lambda$. Thus

$$
    \begin{aligned}
    𝔼[Y \mid X] & =\exp \left(X^{\prime} \beta\right) \cr
    \mathop{\mathrm{var}}\nolimits[Y \mid X] & =\exp \left(X^{\prime} \beta\right) .
    \end{aligned}
$$

The first equation shows that the conditional expectation (e.g., the regression function) equals $\exp \left(X^{\prime} \beta\right)$. This is why the model is called Poisson regression.

The log-likelihood function is

$$
    \ell _ {n}(\beta)=\sum _ {i=1}^{n} \log P _ {Y _ {i}}\left(X _ {i} \mid \beta\right)=\sum _ {i=1}^{n}\left(-\exp \left(X _ {i}^{\prime} \beta\right)+Y _ {i} X _ {i}^{\prime} \beta-\log \left(Y _ {i}!\right)\right) .
$$

The MLE $\widehat{\beta}$ is the value $\beta$ which maximizes $\ell _ {n}(\beta)$.

**Note (addendum).** Mathematical completion: Note that $Y \in ℤ _ {\ge 0} = \lbrace0, 1, 2, \dots\rbrace$ takes *non-negative* integer values (including ${0}$, where the prose writes "positive integers $Y \in \lbrace0, 1, 2, \dots\rbrace$"). Because $\lambda(x) = \exp(x'\beta) \gt 0$ for all $x, \beta \in ℝ^{k}$, $P _ {j}(x) \gt 0$ for all $j \ge 0$ and the Maclaurin series $\sum _ {j=0}^{\infty} \frac{\lambda(x)^{j}}{j!} = \exp(\lambda(x))$ yields $\sum _ {j=0}^{\infty} P _ {j}(x) = 1$. Re-indexing the factorial moments (`hansen_2022_probabilitystatistics :: Result (3.6 Poisson moments)`) gives $𝔼[Y \mid X = x] = e^{-\lambda(x)}\sum _ {j=1}^{\infty}\frac{\lambda(x)^{j}}{(j-1)!} = \lambda(x)e^{-\lambda(x)}\sum _ {m=0}^{\infty}\frac{\lambda(x)^{m}}{m!} = \lambda(x)$ and $𝔼[Y(Y - 1) \mid X = x] = e^{-\lambda(x)}\sum _ {j=2}^{\infty}\frac{\lambda(x)^{j}}{(j-2)!} = \lambda(x)^{2}$, whence $\mathop{\mathrm{var}}\nolimits[Y \mid X = x] = 𝔼[Y(Y - 1) \mid X = x] + 𝔼[Y \mid X = x] - (𝔼[Y \mid X = x])^{2} = \lambda(x) = \exp(x'\beta)$ (conditional equidispersion).

**Note.** Section 26.11 Count Data. Source passage: Ch_26/Ch_26.md, lines 559-589; manuscript p. 845-846.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
