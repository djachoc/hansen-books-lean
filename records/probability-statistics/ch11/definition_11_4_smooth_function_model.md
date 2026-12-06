[Probability and Statistics: records](../README.md) / [`ch11`](README.md)

### Definition (11.4 smooth function model)

**Depends on:** Definition (11.2 transformed sample mean)

**Statement.**
Many parameters of interest can be written in the form

$$
    \beta=h(\theta)=h(𝔼[g(X)])
$$

where $X, g$, and $h$ are possibly vector-valued. When $h$ is continuously differentiable this is often called the **smooth function model**. The standard estimators take the plug-in form

$$
    \begin{aligned}
    & \widehat{\beta}=h(\widehat{\theta}) \cr
    & \widehat{\theta}=\frac{1}{n} \sum _ {i=1}^{n} g\left(X _ {i}\right) .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Requires $g : ℝ^{m} \to ℝ^{\ell}$ to be Borel measurable with $𝔼\Vert g(X)\Vert \lt \infty$, while $h : U \to ℝ^{k}$ need only be defined and continuously differentiable on an open neighborhood $U \subseteq ℝ^{\ell}$ of $\theta = 𝔼[g(X)]$ (as in ratios or variance functions where denominators or square-root arguments degenerate outside $U$; cf. `hansen_2022_econometrics :: Definition (6.6 smooth function model)` and `hansen_2022_econometrics :: Definition (6.6 plug-in estimator)`). When $U \subsetneq ℝ^{\ell}$, $\widehat{\theta}$ may fall outside $U$ with positive finite-sample probability, so $\widehat{\beta} = h(\widehat{\theta})$ is defined on the event $\lbrace\widehat{\theta} \in U\rbrace$; in Lean 4 / `Mathlib` one extends $h$ Borel-measurably by a default value (such as ${0}$) on $ℝ^{\ell} \setminus U$, which leaves all asymptotic limits unchanged whenever $\widehat{\theta} \xrightarrow{p} \theta \in U$ so $ℙ[\widehat{\theta} \in U] \to 1$.

**Note.** Section 11.4 Smooth Functions. Source passage: Ch_11/Ch_11.md, lines 122-135; manuscript p. 227.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
