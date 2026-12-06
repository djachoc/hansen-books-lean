[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Definition (11.10 moment matrices)

**Depends on:** Definition (11.9 moment equation estimator), Definition 11.1

**Statement.**
We next consider the asymptotic distribution. Define the moment matrices

$$
    \begin{aligned}
    \Omega & =\mathop{\mathrm{var}}\nolimits\left[m\left(X, \beta _ {0}\right)\right] \cr
    𝑸 & =𝔼\left[\frac{\partial}{\partial \beta} m\left(X, \beta _ {0}\right)^{\prime}\right] .
    \end{aligned}
$$

Let $𝒩$ be a neighborhood of $\beta _ {0}$.

**Note (addendum).** Mathematical completion: Under $𝔼[m(X, \beta _ {0})] = 0$, existence of $\Omega = \mathop{\mathrm{var}}\nolimits[m(X, \beta _ {0})] = 𝔼[m(X, \beta _ {0})m(X, \beta _ {0})^{\prime}] \in ℝ^{k \times k}$ requires $𝔼\Vert m(X, \beta _ {0})\Vert^{2} \lt \infty$. Writing $𝑸 = 𝔼[\frac{\partial}{\partial \beta}m(X, \beta _ {0})^{\prime}] \in ℝ^{k \times k}$ (whose $(a, b)$ entry is $𝔼[\partial m _ {b}(X, \beta _ {0})/\partial \beta _ {a}]$) requires $\beta \mapsto m(X, \beta)$ to be differentiable at $\beta _ {0}$ almost surely with $𝔼\Vert\frac{\partial}{\partial \beta}m(X, \beta _ {0})^{\prime}\Vert \lt \infty$; when $\Vert m(x, \beta _ {1}) - m(x, \beta _ {2})\Vert \le L(x)\Vert\beta _ {1} - \beta _ {2}\Vert$ on an open neighborhood $𝒩$ of $\beta _ {0}$ with $𝔼[L(X)] \lt \infty$, Dominated Convergence (Theorem A.26; cf. Newey and McFadden (1994, Lemma 3.6) for the subcase where $m(x, \cdot)$ is continuously differentiable on $𝒩$) bounds all difference quotients by $L(X)$ and equates $𝑸$ with the population Jacobian $\frac{\partial}{\partial \beta}𝔼[m(X, \beta)^{\prime}]\big\vert _ {\beta = \beta _ {0}}$ used in Assumption 2 of Theorem 11.4 (whereas for nonsmooth kinked moments, defining $𝑸 := \frac{\partial}{\partial \beta}𝔼[m(X, \beta)^{\prime}]\big\vert _ {\beta = \beta _ {0}}$ directly avoids sample differentiability, as in `hansen_2022_econometrics :: Definition (22.6 expected Hessian matrix)`).

**Note.** Section 11.10 Asymptotic Distribution for Moment Equations. Source passage: Ch_11/Ch_11.md, lines 746-755; manuscript p. 238.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
