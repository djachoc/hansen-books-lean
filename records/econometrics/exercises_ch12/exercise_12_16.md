[Econometrics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.16

**Depends on:** Definition (12.7 linear reduced form and least squares estimators), Definition (12.9 instrumental variables and indirect least squares estimators), Theorem 12.2

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.16** Take a linear equation with endogeneity and a just-identified linear reduced form $Y=$ $X \beta+e$ with $X=\gamma Z+u _ {2}$ where both $X$ and $Z$ are scalar ${1 \times 1}$. Assume that $𝔼[Z e]=0$ and $𝔼\left[Z u _ {2}\right]=0$.

(a) Derive the reduced form equation $Y=Z \lambda+u _ {1}$. Show that $\beta=\lambda / \gamma$ if ${\gamma \neq 0}$, and that $𝔼[Z u]=0$.
(b) Let $\widehat{\lambda}$ denote the OLS estimate from linear regression of $Y$ on $Z$, and let $\widehat{\gamma}$ denote the OLS estimate from linear regression of $X$ on $Z$. Write $\theta=(\lambda, \gamma)^{\prime}$ and let $\widehat{\theta}=(\widehat{\lambda}, \widehat{\gamma})^{\prime}$. Define $u=\left(u _ {1}, u _ {2}\right)$. Write $\sqrt{n}(\widehat{\theta}-\theta)$ using a single expression as a function of the error $u$.
(c) Show that $𝔼[Z u]=0$.
(d) Derive the joint asymptotic distribution of $\sqrt{n}(\widehat{\theta}-\theta)$ as $n \rightarrow \infty$. Hint: Define $\Omega _ {u}=𝔼\left[Z^{2} u u^{\prime}\right]$.
(e) Using the previous result and the Delta Method find the asymptotic distribution of the Indirect Least Squares estimator $\widehat{\beta}=\widehat{\lambda} / \widehat{\gamma}$.
(f) Is the answer in (e) the same as the asymptotic distribution of the 2SLS estimator in Theorem 12.2? Hint: Show that $\left(1 \quad -\beta\right) u=e$ and $\left(1 \quad -\beta\right) \Omega _ {u}\binom{1}{-\beta}=𝔼\left[Z^{2} e^{2}\right]$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume an i.i.d. sample $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ satisfying $𝔼[Z^{2}] \gt 0$, finite fourth moments $𝔼[Y^{4}] \lt \infty$, $𝔼[X^{4}] \lt \infty$, $𝔼[Z^{4}] \lt \infty$ (ensuring $\Omega _ {u} = 𝔼[Z^{2}uu^{\prime}]$ is finite by `Result (Cauchy-Schwarz Inequality B.32)` and `Result (Minkowski's Inequality B.34)`), and $𝔼[Z^{2}e^{2}] \gt 0$ (or $\Omega _ {u} \gt 0$) for non-degenerate asymptotic normality in parts (d)–(f).

**Note.** Section 12.43 Exercises. Source passage: Ch_12/Ch_12.md, lines 3585-3592; manuscript p. 410.
