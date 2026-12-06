[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Definition 10.4

**Depends on:** Definition 10.3

**Statement.**
**Definition 10.4** The **maximum likelihood estimator** $\widehat{\theta}$ of $\theta$ is the value which maximizes $L _ {n}(\theta)$ :

$$
    \widehat{\theta}=\underset{\theta \in \Theta}{\mathop{\mathrm{argmax}}\nolimits} L _ {n}(\theta) .
$$

**Note (addendum).** Mathematical completion: In general $\mathop{\mathrm{argmax}}\nolimits _ {\theta \in \Theta} L _ {n}(\theta) = \lbrace\theta^{\ast} \in \Theta : \forall \theta \in \Theta,\thinspace L _ {n}(\theta^{\ast}) \ge L _ {n}(\theta)\rbrace$ is a subset of $\Theta$ that may be empty (for instance on an open parameter space $\Theta = (0, 1)$ in the Bernoulli model when $\bar{X} _ {n} \in \lbrace0, 1\rbrace$, or in an unconstrained two-component normal mixture with unequal variances where $L _ {n}(\mu _ {1}, \sigma _ {1}^{2}, \dots) \to +\infty$ as $\mu _ {1} = X _ {1}$ and $\sigma _ {1}^{2} \downarrow 0$, as in van der Vaart (1998, Example 5.51)) or multi-valued (as for even $n$ in `Example (10.6 double exponential location)`). Formalizing $\widehat{\theta}$ as a random vector further requires a measurable selector $\widehat{\theta} : 𝒳^{n} \to \Theta$, which exists whenever $\Theta \subseteq ℝ^{m}$ is compact and $(x, \theta) \mapsto f(x \mid \theta)$ is a Carathéodory function (measurable in $x$ and continuous in $\theta$) by the Measurable Maximum Theorem (Jennrich (1969, Lemma 2), Aliprantis and Border (2006, Theorem 18.19)); compare Newey and McFadden (1994, Definition (the maximum likelihood estimator)) and `hansen_2022_econometrics :: Definition (22.1 m-estimator and criterion function)`.

**Note.** Section 10.3 Likelihood. Source passage: Ch_10/Ch_10.md, lines 69-73; manuscript p. 194.

**Note (references).** (1) Aliprantis, Charalambos D. and Kim C. Border (2006): *Infinite Dimensional Analysis: A Hitchhiker’s Guide*, Third Edition, Springer. · [DOI 10.1007/3-540-29587-9](https://doi.org/10.1007/3-540-29587-9) · [ISBN 978-3-540-32696-0](https://openlibrary.org/books/OL9056336M) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731) (4) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (5) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
