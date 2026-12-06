[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.12 hypothesis testing)

**Depends on:** none

**Statement.**
A typical goal in an econometric exercise is to assess whether or not a coefficient $\beta$ equals a specific value $\beta _ {0}$. Often the specific value to be tested is $\beta _ {0}=0$ but this is not essential. This is called **hypothesis testing**, a subject which will be explored in detail in Chapter 9.

For simplicity write the coefficient to be tested as $\beta$. The **null hypothesis** is

$$
    ℍ _ {0}: \beta=\beta _ {0} . \qquad (5.13)
$$

This states that the hypothesis is that the true value of $\beta$ equals the hypothesized value $\beta _ {0}$.

The alternative hypothesis is the complement of $ℍ _ {0}$, and is written as

$$
    ℍ _ {1}: \beta \neq \beta _ {0} .
$$

This states that the true value of $\beta$ does not equal the hypothesized value.

We are interested in testing $ℍ _ {0}$ against $ℍ _ {1}$. The method is to design a statistic which is informative about $ℍ _ {1}$. If the observed value of the statistic is consistent with random variation under the assumption that $ℍ _ {0}$ is true, then we deduce that there is no evidence against $ℍ _ {0}$ and consequently do not reject $ℍ _ {0}$. However, if the statistic takes a value which is unlikely to occur under the assumption that $ℍ _ {0}$ is true, then we deduce that there is evidence against $ℍ _ {0}$ and consequently we reject $ℍ _ {0}$ in favor of $ℍ _ {1}$. The main steps are to design a test statistic and to characterize its sampling distribution.

**Note (addendum).** Mathematical completion: In the full normal regression model parameterized by $(\beta _ {1}, \dots, \beta _ {k}, \sigma^{2}) \in ℝ^{k} \times (0, \infty)$ (plus the unrestricted regressor law $G _ {X}$), testing a single coordinate $ℍ _ {0} : \beta _ {j} = \beta _ {0}$ against $ℍ _ {1} : \beta _ {j} \ne \beta _ {0}$ specifies a **composite** null hypothesis $\Theta _ {0} = \lbrace(\beta, \sigma^{2}) \in ℝ^{k} \times (0, \infty) : \beta _ {j} = \beta _ {0}\rbrace$ (`hansen_2022_probabilitystatistics :: Definition 13.4`) rather than a simple singleton hypothesis, because the remaining $k - 1$ coefficients $\beta _ {-j} \in ℝ^{k-1}$ and the error variance $\sigma^{2} \gt 0$ are unrestricted nuisance parameters under $ℍ _ {0}$.

**Note.** Section 5.12 t Test. Source passage: Ch_05/Ch_05.md, lines 528-528, 531-547; manuscript p. 150.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
