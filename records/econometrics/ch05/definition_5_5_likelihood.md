[Econometrics: records](../README.md) / [`ch05`](README.md)

### Definition (5.5 likelihood)

**Depends on:** none

**Statement.**
The **likelihood** is the name for the joint probability density of the data, evaluated at the observed sample, and viewed as a function of the parameters. The maximum likelihood estimator is the value which maximizes this likelihood function.

**Note (addendum).** Mathematical completion: Relative to a $\sigma$-finite dominating measure $\mu$ on the sample space (`hansen_2022_probabilitystatistics :: Definition 10.3`), the likelihood function is the Radon–Nikodym density $L _ {n}(\theta) = \frac{dP _ {\theta}}{d\mu}(\text{data})$. In regression models where the marginal distribution of the regressors $𝑿$ is governed by a parameter (or nonparametric law) $\psi$ that is variation-free of $(\beta, \sigma^{2})$, the joint density factors as $f(𝒚, 𝒙 \mid \beta, \sigma^{2}, \psi) = f(𝒚 \mid 𝒙; \beta, \sigma^{2})f _ {𝑿}(𝒙; \psi)$ with $f _ {𝑿}(𝑿; \psi) \gt 0$ almost surely, so maximizing the full joint likelihood over $(\beta, \sigma^{2})$ is algebraically identical to maximizing the conditional likelihood $f(𝒀 \mid 𝑿; \beta, \sigma^{2})$.

**Note.** Section 5.5 Normal Regression Model. Source passage: Ch_05/Ch_05.md, lines 186-186; manuscript p. 142.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
