[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Definition (6.7 plug-in estimator)

**Depends on:** Definition (6.6 analog estimator of a transformed mean), Definition (6.7 functions of population moments)

**Statement.**
The **plug-in estimator** for $\beta=h(𝔼[g(X)])$ is

$$
    \widehat{\beta}=h(\widehat{\theta})=h\left(\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}\right)\right) .
$$

It is called a plug-in estimator because we "plug-in" the estimator $\widehat{\theta}$ into the formula $\beta=h(\theta)$.

**Note (addendum).** Mathematical completion: Well-definedness of both $\beta = h(𝔼[g(X)])$ and $\widehat{\beta} = h(\frac{1}{n}\sum _ {i=1}^{n}g(X _ {i}))$ requires $n \ge 1$, Borel-measurable maps $g : D _ {g} \to ℝ^{q}$ (with $ℙ(X \in D _ {g}) = 1$ and $𝔼\Vert g(X)\Vert \lt \infty$) and $h : D _ {h} \to ℝ^{k}$ ($D _ {h} \subseteq ℝ^{q}$), together with both $𝔼[g(X)] \in D _ {h}$ and $ℙ(\frac{1}{n}\sum _ {i=1}^{n}g(X _ {i}) \in D _ {h}) = 1$ (cf. `Definition (11.4 smooth function model)` and companion `hansen_2022_econometrics :: Definition (11.5 plug-in estimator of cross-equation parameter function)`). If $g(X) \in C$ almost surely for a convex subset $C \subseteq D _ {h}$, then $\frac{1}{n}\sum _ {i=1}^{n}g(X _ {i}) \in C \subseteq D _ {h}$ holds automatically for every $n \ge 1$; otherwise $\widehat{\theta}$ can fall outside $D _ {h}$ with positive finite-sample probability even when $\theta \in D _ {h}$ (for example, $\beta = \log(𝔼[X])$ when $𝔼[X] \gt 0$ but $ℙ(\bar{X} _ {n} \le 0) \gt 0$).

**Note.** Section 6.7 Functions of Parameters. Source passage: Ch_06/Ch_06.md, lines 205-211; manuscript p. 134.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
