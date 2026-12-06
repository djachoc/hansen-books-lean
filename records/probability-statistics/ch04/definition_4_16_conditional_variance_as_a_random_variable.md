[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition (4.16 conditional variance as a random variable)

**Depends on:** Definition 4.15

**Statement.**
We can also define $\mathop{\mathrm{var}}\nolimits[Y \mid X]=\sigma^{2}(X)$, the conditional variance treated as a random variable.

**Note (addendum).** Mathematical completion: For any joint distribution of $(Y, X)$ (without assuming discrete PMFs or continuous densities) satisfying $𝔼[Y^{2}] \lt \infty$, `Theorem 4.26` defines $\sigma(X)$-measurable random variables $m(X) = 𝔼[Y \mid X] \in L^{2}(ℙ)$ and $𝔼[Y^{2} \mid X] \in L^{1}(ℙ)$, so $\sigma^{2}(X) = \mathop{\mathrm{var}}\nolimits[Y \mid X] := 𝔼[(Y - 𝔼[Y \mid X])^{2} \mid X] = 𝔼[Y^{2} \mid X] - (𝔼[Y \mid X])^{2} \ge 0$ is well-defined $ℙ$-almost surely in $L^{1}(ℙ)$ (Davidson (1994, Lemma 10.13); `hansen_2022_econometrics :: Definition 2.1`, with $\sigma^{2}(X)$ $ℙ$-a.s. constant corresponding to homoskedasticity in `hansen_2022_econometrics :: Definition 2.3` and non-constancy to heteroskedasticity in `hansen_2022_econometrics :: Definition 2.4`).

**Note.** Section 4.16 Conditional Variance. Source passage: Ch_04/Ch_04.md, lines 929-929; manuscript p. 97.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
