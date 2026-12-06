[Econometrics: records](../README.md) / [`notation`](README.md)

### Definition (notation: Notation)

**Depends on:** none

**Statement.**
Real numbers (elements of the real line $ℝ$, also called **scalars**) are written using lower case italics such as $x$.

Vectors (elements of $ℝ^{k}$) are typically written by lower case italics such as $x$, and sometimes using lower case bold italics such as $𝒙$ (for matrix algebra expressions), For example, we write

$$
    x=\left(\begin{array}{c}
    x _ {1} \cr
    x _ {2} \cr
    \vdots \cr
    x _ {k}
    \end{array}\right) .
$$

Vectors by default are written as column vectors. The **transpose** of $x$ is the row vector

$$
    x^{\prime}=\left(\begin{array}{llll}
    x _ {1} & x _ {2} & \cdots & x _ {m}
    \end{array}\right) .
$$

There is diversity between fields concerning the choice of notation for the transpose. The notation $x^{\prime}$ is the most common in econometrics. In statistics and mathematics the notation $x^{\top}$ is typically used, or occassionally $x^{t}$.

Matrices are written using upper case bold italics. For example

$$
    𝑨=\left[\begin{array}{ll}
    a _ {11} & a _ {12} \cr
    a _ {21} & a _ {22}
    \end{array}\right] .
$$

Random variables and vectors are written using upper case italics such as $X$.

We typically use Greek letters such as ${\beta, \theta}$, and $\sigma^{2}$ to denote parameters of a probability model. Estimators are typically denoted by putting a hat “^”, tilde “~” or bar “-” over the corresponding letter, e.g. $\widehat{\beta}$ and $\widetilde{\beta}$ are estimators of $\beta$.

**Note (printed slip).** The displayed transpose is printed with last component x_m, while the column vector it transposes ends in x_k. Read x_k.

**Note (addendum).** Mathematical completion: Under the default column-vector convention (matching `hansen_2022_probabilitystatistics :: Definition (notation: Notation)`), $x \in ℝ^{k}$ ($k \ge 1$) is identified with a $k \times 1$ matrix (`Matrix.col` in `Mathlib`), $x^{\prime}$ with a $1 \times k$ row matrix (`Matrix.row`), and ${1 \times 1}$ matrices with scalars in $ℝ$, so $x^{\prime}y = \sum _ {j=1}^{k}x _ {j}y _ {j} \in ℝ$ (`dotProduct`) is the Euclidean inner product and $xy^{\prime} \in ℝ^{k \times k}$ is the rank-one outer product. Crucially for matrix calculus and delta-method formulas across the volume, for scalar $g : ℝ^{k} \to ℝ$ the gradient $\frac{\partial}{\partial\beta}g(\beta) \in ℝ^{k \times 1}$ is a column vector and $\frac{\partial}{\partial\beta^{\prime}}g(\beta) = \bigl(\frac{\partial}{\partial\beta}g(\beta)\bigr)^{\prime} \in ℝ^{1 \times k}$ (`Definition (A.20 vector derivative)`), whereas for vector-valued $g : ℝ^{k} \to ℝ^{q}$ Hansen defines $𝑮(\beta) = \frac{\partial}{\partial\beta}g(\beta)^{\prime} \in ℝ^{k \times q}$ (`Theorem A.6`; `Theorem 6.8`), which is the transpose of the standard $q \times k$ Fréchet Jacobian $Dg(\beta) = \frac{\partial}{\partial\beta^{\prime}}g(\beta)$ (`fderiv ℝ g β` in `Mathlib`), so first-order expansions and asymptotic covariances appear in transposed form as $𝑮(\beta)^{\prime}(\widehat{\beta} - \beta)$ and $𝑮^{\prime}𝑽𝑮$. Formalization must also disambiguate overloaded typography by type: lower-case italics ($x$) denote scalars or column vectors, upper-case italics ($X$) denote scalar random variables or $(ℱ, ℬ(ℝ^{k}))$-measurable random vectors $X : \Omega \to ℝ^{k}$ (while upper-case bold $𝑿 \in ℝ^{n \times k}$ in regression chapters stacks transposed observations $X _ {i}^{\prime}$ as rows), prime ($^{\prime}$) denotes both `Matrix.transpose` and univariate differentiation $g^{\prime}(u)$, and estimators $\widehat{\beta}, \widetilde{\beta}$ are Borel-measurable maps of the sample (defined on the event where sample design matrices are nonsingular whenever matrix inversion is invoked).

**Note.** Source passage: Notation/Notation.md, lines 3-37; manuscript p. xxi.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
