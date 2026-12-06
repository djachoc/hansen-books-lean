[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Procedure (11.7 parametric method of moments)

**Depends on:** Definition (11.3 sample raw moment)

**Statement.**
Let $f(x \mid \beta)$ be a parametric density with parameter vector $\beta \in ℝ^{m}$. The moments of the model are

$$
    \mu _ {k}(\beta)=\int x^{k} f(x \mid \beta) d x.
$$

These are mappings from the parameter space to $ℝ$.

Estimate the first $m$ moments from the data, thus

$$
    \widehat{\mu} _ {k}=\frac{1}{n} \sum _ {i=1}^{n} X _ {i}^{k},
$$

$k=1, \ldots, m$. Take the $m$ moment equations

$$
    \begin{gathered}
    \mu _ {1}(\beta)=\widehat{\mu} _ {1} \cr
    \vdots \cr
    \mu _ {m}(\beta)=\widehat{\mu} _ {m} .
    \end{gathered}
$$

These are $m$ equations and $m$ unknowns. Solve for the solution $\widehat{\beta}$. This is the method of moments estimator of $\beta$. In some cases the solution can be found algebraically. In other cases the solution must be found numerically.

In some cases moments other than the first $m$ integer moments may be selected. For example, if the density is symmetric then there is no information in odd moments above 1, so only even moments above 1 should be used.

**Note (addendum).** Mathematical completion: Well-posedness over a parameter space $B \subseteq ℝ^{m}$ requires $𝔼 _ {\beta}\vert X\vert^{m} \lt \infty$ (or $𝔼 _ {\beta}\Vert g(X)\Vert \lt \infty$ for a general Borel-measurable $m \times 1$ moment vector $g(X)$, writing $\mu(\beta) = \int g(x)\thinspace dP _ {\beta}(x)$ so discrete and continuous models are treated uniformly) for all $\beta \in B$ (cf. `hansen_2022_econometrics :: Definition (13.3 method of moments estimator)`). Having $m$ equations in $m$ unknowns does not by itself guarantee existence or uniqueness (`hansen_2022_econometrics :: Definition (13.2 identification of moment equations)`): global uniqueness of the population parameter requires the moment map $\mu : B \to \mu(B) \subseteq ℝ^{m}$ to be injective, and in finite samples $\widehat{\mu}$ may fall outside the image $\mu(B)$ with positive probability so no exact root $\widehat{\beta} \in B$ exists (as in `Exercise 11.5` when sample variance does not exceed sample mean); solvability in $B$ holds with probability tending to ${1}$ whenever $\widehat{\mu} \xrightarrow{p} \mu(\beta _ {0})$ and $\mu(\beta _ {0}) \in \mathop{\mathrm{int}}\nolimits(\mu(B))$.

**Note.** Section 11.7 Parametric Models. Source passage: Ch_11/Ch_11.md, lines 496-522; manuscript p. 233-234.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
