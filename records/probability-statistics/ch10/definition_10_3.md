[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition 10.3

**Depends on:** Definition 10.1

**Statement.**
**Definition 10.3** The **likelihood function** is

$$
    L _ {n}(\theta) \equiv f\left(X _ {1}, \ldots, X _ {n} \mid \theta\right)=\prod _ {i=1}^{n} f\left(X _ {i} \mid \theta\right)
$$

for continuous random variables and

$$
    L _ {n}(\theta) \equiv \prod _ {i=1}^{n} \pi\left(X _ {i} \mid \theta\right)
$$

for discrete random variables.

**Note (addendum).** Mathematical completion: By Tonelli's theorem (Bass (2024, Theorem 11.3)) and Radon–Nikodym uniqueness (Bass (2024, Theorem 13.4)), for any fixed $\theta \in \Theta$ the product density $f _ {n}(x _ {1}, \dots, x _ {n} \mid \theta) = \prod _ {i=1}^{n} p _ {\theta}(x _ {i})$ is a valid Radon–Nikodym derivative $\frac{dP _ {\theta}^{\otimes n}}{d\mu^{\otimes n}}$ integrating to ${1}$ over $𝒳^{n}$. Because $L _ {n}(\theta)$ evaluates $p _ {\theta}(X _ {i})$ across all $\theta \in \Theta$ at a single realization $(X _ {1}, \dots, X _ {n})$—and modifying each $p _ {\theta}$ on a $\theta$-dependent $\mu$-null set $N _ {\theta}$ can alter $\sup _ {\theta \in \Theta} L _ {n}(\theta)$ when $\Theta$ is uncountable—formalization requires fixing a concrete version $(x, \theta) \mapsto p _ {\theta}(x)$ (for instance, continuous in $\theta$ for each $x$) before forming $L _ {n}(\theta)$; see van der Vaart (1998, Example 5.3) and `hansen_2022_econometrics :: Definition (5.5 likelihood)`.

**Note.** Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 51-63; manuscript p. 193.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
