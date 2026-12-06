[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.3 Schwarz Criterion and marginal likelihood)

**Depends on:** Definition (28.2 likelihood BIC and AIC)

**Statement.**
The **Bayesian Information Criterion (BIC)**, also known as the **Schwarz Criterion**, was introduced by Schwarz (1978). It is appropriate for parametric models estimated by maximum likelihood and is used to select the model with the highest approximate probability of being the true model.

Let $\pi(\theta)$ be the prior density for $\theta$. The joint density of $Y$ and $\theta$ is $f(y, \theta) \pi(\theta)$. The marginal density of $Y$ is

$$
    p(y)=\int f(y, \theta) \pi(\theta) d \theta .
$$

The marginal density $p(Y)$ evaluated at the observations is known as the **marginal likelihood**.

**Note (addendum).** Mathematical completion: Let $(𝒴^{n}, 𝒜^{\otimes n}, \mu^{\otimes n})$ and $(\Theta, ℬ _ {\Theta}, \mathrm{Leb} _ {K})$ be $\sigma$-finite spaces and assume $(y, \theta) \mapsto f(y, \theta) \ge 0$ is $𝒜^{\otimes n} \otimes ℬ _ {\Theta}$-measurable with $\int _ {𝒴^{n}} f(y, \theta)\thinspace d\mu^{\otimes n}(y) = 1$ for all $\theta \in \Theta$ (`hansen_2022_probabilitystatistics :: Definition (16.2 marginal density)`). When $\pi : \Theta \to [0, \infty)$ is a proper prior density ($\int _ {\Theta} \pi(\theta)\thinspace d\theta = 1$), Tonelli's theorem gives $\int _ {𝒴^{n}} p(y)\thinspace d\mu^{\otimes n}(y) = 1$ and $0 \lt p(Y) \lt \infty$ almost surely under the marginal law $p(y)\thinspace d\mu^{\otimes n}(y)$. By contrast, when $\pi(\theta) \equiv C \gt 0$ is an improper flat prior on an unbounded space $\Theta = ℝ^{K}$ as in the proof of `Theorem 28.1`, $p(y)$ is no longer a normalized probability density over $y$ and $0 \lt p(Y) \lt \infty$ requires integrable likelihood $\int _ {ℝ^{K}} f(Y, \theta)\thinspace d\theta \lt \infty$ at the observed $Y$.

**Note.** Introduces the Bayesian Information Criterion (Schwarz Criterion) setting and defines the marginal density $p(y)$ and marginal likelihood $p(Y)$ under prior density $\pi(\theta)$. Section 28.3 Bayesian Information Criterion. Source passage: Ch_28/Ch_28.md, lines 103-111; manuscript p. 872.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (2) Schwarz, Gideon (1978): “Estimating the dimension of a model,” *The Annals of Statistics*, 6, 461-464. · [DOI 10.1214/aos/1176344136](https://doi.org/10.1214/aos/1176344136)
