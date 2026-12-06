[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition 10.5

**Depends on:** Definition 10.3

**Statement.**
**Definition 10.5** The **log-likelihood function** is

$$
    \ell _ {n}(\theta) \equiv \log L _ {n}(\theta)=\sum _ {i=1}^{n} \log f\left(X _ {i} \mid \theta\right) .
$$

**Note (addendum).** Mathematical completion: To ensure $\ell _ {n} : \Theta \to [-\infty, \infty)$ is everywhere defined even when $f(X _ {i} \mid \theta) = 0$ for some $i$ (as in `Example (10.6 uniform upper endpoint)` when $\theta \lt \max _ {i \le n} X _ {i}$; see van der Vaart (1998, Example 5.3)), adopt the extended-real convention $\log 0 := -\infty$ with $a + (-\infty) = -\infty$ for $a \lt +\infty$ (and in discrete models $0^{0} := 1$, equivalently $0 \log 0 := 0$, when $X _ {i}$ and a boundary parameter coincide). Since $0 \le f(X _ {i} \mid \theta) \lt \infty$ for all $i = 1, \dots, n$, $\log L _ {n}(\theta) = \sum _ {i=1}^{n} \log f(X _ {i} \mid \theta)$ holds identically in $[-\infty, \infty)$ without $\infty - \infty$ indeterminacies.

**Note.** Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 97-101; manuscript p. 194.

**Note (references).** (1) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
