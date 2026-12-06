[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Definition (11.10 plug-in moment covariance estimator)

**Depends on:** Definition (11.10 moment matrices), Definition (11.9 moment equation estimator)

**Statement.**
The variance is estimated by the plug-in principle.

$$
    \begin{aligned}
    & \widehat{𝑽}=\widehat{𝑸}^{-1 '} \widehat{\Omega} \widehat{𝑸}^{-1} \cr
    & \widehat{\Omega}=\frac{1}{n} \sum _ {i=1}^{n} m\left(X _ {i}, \widehat{\beta}\right) m\left(X _ {i}, \widehat{\beta}\right)^{\prime} \cr
    & \widehat{𝑸}=\frac{1}{n} \sum _ {i=1}^{n} \frac{\partial}{\partial \beta} m\left(X _ {i}, \widehat{\beta}\right)^{\prime} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Forming $\widehat{𝑸}$ and proving $\widehat{𝑽} \xrightarrow{p} 𝑽$ requires, in addition to Theorem 11.4 (with $𝔼[L(X)^{2}] \lt \infty$), that $\beta \mapsto m(X, \beta)$ is continuously differentiable almost surely on an open neighborhood $𝒩$ of $\beta _ {0}$ (or at least differentiable near $\beta _ {0}$ and continuous in derivative at $\beta _ {0}$ a.s.) with local envelope $\sup _ {\beta \in 𝒩}\Vert\frac{\partial}{\partial \beta}m(X, \beta)^{\prime}\Vert \le D(X)$ satisfying $𝔼[D(X)] \lt \infty$ (cf. `hansen_2022_econometrics :: Definition (13.25 nonlinear GMM covariance matrix estimators)` and `hansen_2022_econometrics :: Definition (22.8 sandwich covariance matrix estimator)`). On a compact ball $\overline{B}(\beta _ {0}, r) \subseteq 𝒩$, $\Vert m(X, \beta)m(X, \beta)^{\prime}\Vert \le 2(\Vert m(X, \beta _ {0})\Vert^{2} + r^{2}L(X)^{2}) \in L^{1}$, so Newey and McFadden (1994, Lemma 4.3) (or the ULLN of Theorem 11.3 / Theorem 18.2) combined with $\widehat{\beta} \xrightarrow{p} \beta _ {0}$ yields $\widehat{\Omega} \xrightarrow{p} 𝔼[m(X, \beta _ {0})m(X, \beta _ {0})^{\prime}] = \Omega$ (note that $\widehat{\Omega} \ge 0$ is always positive semidefinite and equals the centered sample covariance whenever $\bar{m} _ {n}(\widehat{\beta}) = 0$) and $\widehat{𝑸} \xrightarrow{p} 𝔼[\frac{\partial}{\partial \beta}m(X, \beta _ {0})^{\prime}] = 𝑸$. Because $\det 𝑸 \ne 0$ and $\det(\cdot)$ is continuous, $ℙ[\det \widehat{𝑸} \ne 0] \to 1$, and Theorem 7.7 gives $\widehat{𝑽} = \widehat{𝑸}^{-1\prime}\widehat{\Omega}\widehat{𝑸}^{-1} \xrightarrow{p} 𝑸^{-1\prime}\Omega 𝑸^{-1} = 𝑽$ (Newey and McFadden (1994, Theorem 4.5)).

**Note.** Section 11.10 Asymptotic Distribution for Moment Equations. Source passage: Ch_11/Ch_11.md, lines 775-783; manuscript p. 239.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
