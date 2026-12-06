[Econometrics: records](../README.md) / [`ch22`](README.md)

### Definition (22.1 m-estimator and criterion function)

**Depends on:** none

**Statement.**
An m-estimator is defined as a minimizer of a sample average

$$
    \begin{aligned}
    \widehat{\theta} & =\underset{\theta \in \Theta}{\mathop{\mathrm{argmin}}\nolimits} S _ {n}(\theta) \cr
    S _ {n}(\theta) & =\frac{1}{n} \sum _ {i=1}^{n} \rho\left(Y _ {i}, X _ {i}, \theta\right)
    \end{aligned}
$$

where $\rho(Y, X, \theta)$ is some function of ( $Y, X$ ) and a parameter $\theta \in \Theta$. The function $S _ {n}(\theta)$ is called the **criterion function** or **objective function**. For notational simplicity set $\rho _ {i}(\theta)=\rho\left(Y _ {i}, X _ {i}, \theta\right)$.

**Note (addendum).** Mathematical completion: Existence and measurability of a sample minimizer $\widehat{\theta} \in \Theta$ are not automatic for arbitrary $(\Theta, \rho)$: when $\Theta \subset ℝ^{k}$ is compact and $\rho(y, x, \theta)$ is a Carathéodory integrand (Borel measurable in $(y, x)$ for each $\theta \in \Theta$ and continuous in $\theta$ on $\Theta$ for almost every $(y, x){}$), the Weierstrass Extreme Value Theorem guarantees that $\mathop{\mathrm{argmin}}\nolimits _ {\theta \in \Theta} S _ {n}(\theta)$ is nonempty and compact a.s., and the Measurable Maximum Theorem (Jennrich (1969, Lemma 2); Aliprantis and Border (2006, Theorem 18.19)) yields a Borel-measurable selector $\widehat{\theta} : \Omega \to \Theta$; in asymptotic theory (`Theorem 22.1`), exact minimization also relaxes immediately to any measurable approximate minimizer satisfying $S _ {n}(\widehat{\theta}) \le \inf _ {\theta \in \Theta} S _ {n}(\theta) + o _ {p}(1)$.

**Note.** Maximum likelihood is the special case in which $\rho _ i(\theta)$ is the negative log-density function; the prefix "m" stands for "maximum likelihood-type". Section 22.1 Introduction. Source passage: Ch_22/Ch_22.md, lines 9-18; manuscript p. 761.

**Note (references).** (1) Aliprantis, Charalambos D. and Kim C. Border (2006): *Infinite Dimensional Analysis: A Hitchhiker’s Guide*, Third Edition, Springer. · [DOI 10.1007/3-540-29587-9](https://doi.org/10.1007/3-540-29587-9) · [ISBN 978-3-540-32696-0](https://openlibrary.org/books/OL9056336M) (2) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731)
