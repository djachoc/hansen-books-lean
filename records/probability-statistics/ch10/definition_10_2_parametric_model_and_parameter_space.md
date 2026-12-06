[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition (10.2 parametric model and parameter space)

**Depends on:** none

**Statement.**
A **parametric model** for $X$ is a complete probability function depending on an unknown parameter vector $\theta$. (In many of the examples of this chapter the parameter $\theta$ will be scalar but in most actual applications the parameter will be a vector.) In the discrete case, we can write a parametric model as a probability mass function $\pi(X \mid \theta)$. In the continuous case, we can write it as a density function $f(x \mid \theta)$. The parameter $\theta$ belongs to a set $\Theta$ which is called the **parameter space**.

A parametric model specifies that the population distribution is a member of a specific collection of distributions. We often call the collection a **parametric family**.

**Note (addendum).** Mathematical completion: In measure-theoretic (`Mathlib` / `StatLean`) form, let $(𝒳, ℬ)$ be a measurable sample space, $\Theta \subseteq ℝ^{m}$ ($m \ge 1$) a non-empty parameter space, and $\mu$ a fixed $\sigma$-finite dominating measure on $(𝒳, ℬ)$—counting measure in the discrete case, Lebesgue measure in the continuous case, or a sum of singular and Lebesgue measures for mixed/censored laws (Bass (2024, Definition 13.1), Bass (2024, Theorem 13.4)). A dominated parametric statistical model is a family of probability measures $\lbrace P _ {\theta} : \theta \in \Theta\rbrace$ with $P _ {\theta} \ll \mu$ and Radon–Nikodym densities $p _ {\theta}(x) = \frac{dP _ {\theta}}{d\mu}(x) \ge 0$ such that $x \mapsto p _ {\theta}(x)$ is $ℬ$-measurable and $\int _ {𝒳} p _ {\theta}(x)\thinspace d\mu(x) = 1$ for all $\theta \in \Theta$, unifying discrete mass functions $\pi(x \mid \theta)$ (printed as $\pi(X \mid \theta)$ in the text), continuous densities $f(x \mid \theta)$, and mixed econometric likelihoods such as `hansen_2022_econometrics :: Definition (27.5 Tobit maximum likelihood estimator)`.

**Note.** The passage introduces the model, its parameter space and the parametric family together. Section 10.2 Parametric Model. Source passage: Ch_10/Ch_10.md, lines 11-13; manuscript p. 192.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
