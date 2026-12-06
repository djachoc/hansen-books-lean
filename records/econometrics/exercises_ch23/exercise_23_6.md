[Econometrics: records](../README.md) / [`exercises_ch23`](README.md)

### Exercise 23.6

**Depends on:** Definition (23.1 nonlinear regression model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 23.6** Take the model $Y=\exp \left(X^{\prime} \theta\right)+e$ with $𝔼[Z e]=0$, where $X$ is $k \times 1$ and $Z$ is ${\ell \times 1}$.

(a) What relationship between $\ell$ and $k$ is necessary for identification of $\theta$ ?
(b) Describe how to estimate $\theta$ by GMM.
(c) Describe an estimator of the asymptotic covariance matrix.

**Note (addendum).** Mathematical completion (problem hypotheses): For parts (b)–(c), assume $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ are i.i.d. on a compact parameter space $\Theta \subset ℝ^{k}$ with $\theta _ {0} \in \mathop{\mathrm{int}}\nolimits(\Theta)$, $𝔼[\Vert Z\Vert^{2}(Y^{2} + \sup _ {\theta \in \Theta}\exp(2X^{\prime}\theta))] \lt \infty$, $𝔼[\sup _ {\theta \in 𝒩}\Vert ZX^{\prime}\Vert\exp(X^{\prime}\theta)] \lt \infty$ on a neighborhood $𝒩$ of $\theta _ {0}$, unique population moment root $𝔼[Z(Y - \exp(X^{\prime}\theta))] = 0 \iff \theta = \theta _ {0}$ on $\Theta$, $\Omega := 𝔼[e^{2}ZZ^{\prime}] \gt 0$, and weight matrix $\widehat{𝑾} \xrightarrow{p} 𝑾 \gt 0$ such that $𝑮^{\prime}𝑾𝑮$ is nonsingular for $𝑮 := -𝔼[\exp(X^{\prime}\theta _ {0})ZX^{\prime}]$ (Newey and McFadden (1994, Theorems 2.6, 3.4, and 4.5)).

**Note.** Section 23.11 Exercises. Source passage: Ch_23/Ch_23.md, lines 550-554; manuscript p. 788.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4)
