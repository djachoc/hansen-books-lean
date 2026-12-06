[Probability and Statistics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.16

**Depends on:** Definition 10.4, Definition 10.5, Definition 10.6, Theorem 10.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.16** Let $g(x)$ be a density function of a random variable with mean $\mu$ and variance $\sigma^{2}$. Let $X$ be a random variable with density function

$$
    f(x \mid \theta)=g(x)(1+\theta(x-\mu)) .
$$

Assume $g(x), \mu$ and $\sigma^{2}$ are known. The unknown parameter is $\theta$. Assume that $X$ has bounded support so that $f(x \mid \theta) \geq 0$ for all $x$. (Basically, don't worry if $f(x \mid \theta) \geq 0$.)

(a) Verify that $\int _ {-\infty}^{\infty} f(x \mid \theta) d x=1$.
(b) Calculate $𝔼[X]$.
(c) Find the information $ℐ _ {\theta}$ for $\theta$. Write your expression as an expectation of some function of $X$.
(d) Find a simplified expression for $ℐ _ {\theta}$ when $\theta=0$.
(e) Given a random sample $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ write the log-likelihood function for $\theta$.
(f) Find the first-order-condition for the MLE $\widehat{\theta}$ for $\theta$. You will not be able to solve for $\widehat{\theta}$.
(g) Using the known asymptotic distribution for maximum likelihood estimators, find the asymptotic distribution for $\sqrt{n}(\widehat{\theta}-\theta)$ as $n \rightarrow \infty$.
(h) How does the asymptotic distribution simplify when $\theta=0$ ?

**Note (addendum).** Mathematical completion (problem hypotheses): To make the parenthetical nonnegativity and asymptotic normality hypotheses rigorous, assume $\sigma^{2} \gt 0$ (if $\sigma^{2} = 0$, $X = \mu$ a.s. leaves $\theta$ unidentified with $ℐ _ {\theta} = 0$), assume $g(x)$ is supported on a bounded interval $[\mu - M, \mu + M]$ ($0 \lt M \lt \infty$), and restrict $\theta$ to a compact parameter space $\Theta = [-\bar{\theta}, \bar{\theta}]$ with $0 \lt \bar{\theta} \lt 1/M$ and true parameter $\theta \in (-\bar{\theta}, \bar{\theta})$ (containing ${0}$ for parts (d) and (h)). Then $1 + \theta(x - \mu) \ge 1 - \bar{\theta}M \gt 0$ uniformly on the support of $g$ for all $\theta \in \Theta$, ensuring $f(x \mid \theta) \ge 0$ everywhere, parameter-independent support $\lbrace x : g(x) \gt 0\rbrace$, uniform boundedness of $\log(1 + \theta(x - \mu))$ and its $\theta$-derivatives, and $ℐ _ {\theta} \gt 0$ so `Theorem 10.9` applies in parts (g)–(h).

**Note.** Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1436-1451; manuscript p. 224.
