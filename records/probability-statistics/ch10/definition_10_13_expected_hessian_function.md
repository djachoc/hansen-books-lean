[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition (10.13 expected Hessian function)

**Depends on:** Definition (10.4 expected log density), Definition 10.7

**Statement.**
Define

$$
    ℋ _ {\theta}(\theta)=-\frac{\partial^{2}}{\partial \theta \partial \theta^{\prime}} 𝔼[\log f(X \mid \theta)] . \qquad (10.2)
$$

Let $𝒩$ be a neighborhood of $\theta _ {0}$.

**Note (addendum).** Mathematical completion: Assumes $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$ and an open neighborhood $𝒩 \subseteq \mathop{\mathrm{int}}\nolimits(\Theta)$ of $\theta _ {0}$ on which $\ell(\theta) = 𝔼[\log f(X \mid \theta)]$ is finite and twice differentiable, with $ℋ _ {\theta}(\theta _ {0}) = ℋ _ {\theta}$ matching `Definition 10.7` (here the subscript $\theta$ labels the parameter vector of differentiation while the parenthesized $\theta \in 𝒩$ is the evaluation point; compare $𝑸(\theta)$ in `hansen_2022_econometrics :: Definition (22.6 expected Hessian matrix)`).

**Note.** Section 10.13 Asymptotic Normality. Source passage: Ch_10/Ch_10.md, lines 838-844; manuscript p. 210.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
