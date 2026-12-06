[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Definition 6.9

**Depends on:** Definition 6.8

**Statement.**
**Definition 6.9** An estimator $\widehat{\theta}$ of a parameter $\theta$ is **unbiased** in $ℱ$ if bias $[\widehat{\theta}]=0$ for every $F \in ℱ$.

**Note (addendum).** Mathematical completion: Unbiasedness of $\widehat{\theta}$ for $\theta$ across a distribution family $ℱ$ requires universal quantification over *every* $F \in ℱ$: $\Vert\theta(F)\Vert \lt \infty$, $𝔼 _ {F^{\otimes n}}\Vert\widehat{\theta}(X _ {1}, \dots, X _ {n})\Vert \lt \infty$, and $𝔼 _ {F^{\otimes n}}[\widehat{\theta}(X _ {1}, \dots, X _ {n})] = \theta(F)$ (companion `hansen_2022_econometrics :: Definition 4.1`). By Halmos (1946, Theorem 1) and Lee (1990, Theorem 1.1.1), a scalar functional $\theta(F)$ admits an unbiased estimator at sample size $n$ over a nonparametric family $ℱ$ if and only if $\theta(F) = \int \cdots \int \psi(x _ {1}, \dots, x _ {n})\thinspace\prod _ {i=1}^{n}dF(x _ {i})$ is a regular (polynomial) functional of degree at most $n$.

**Note.** The class of population distributions is introduced immediately before the definition. The text illustrates it with the class of distributions having finite mean. Section 6.9 Estimation Bias. Source passage: Ch_06/Ch_06.md, lines 293-293; manuscript p. 136.

**Note (references).** (1) Halmos, Paul R. (1946): “The theory of unbiased estimation,” *The Annals of Mathematical Statistics*, 17, 34-43. · [DOI 10.1214/aoms/1177731020](https://doi.org/10.1214/aoms/1177731020) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Lee, A. J. (1990): *U-Statistics: Theory and Practice*, Marcel Dekker. · [ISBN 0-8247-8253-4](https://openlibrary.org/isbn/0824782534)
