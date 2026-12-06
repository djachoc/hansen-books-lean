[Probability and Statistics: records](../README.md) / [`notation`](README.md)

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

**Note (addendum).** Mathematical completion: Under the default column-vector convention (Magnus and Neudecker (2019, Section 1.3) and Magnus and Neudecker (2019, Section 1.4); matching `hansen_2022_econometrics :: Definition (notation: Notation)`), a vector $x \in ℝ^{k}$ ($k \ge 1$) is identified with a $k \times 1$ matrix (`Matrix.col` in `Mathlib`; `Definition (A.11 vector)`), its transpose $x^{\prime}$ (`Matrix.transpose`; `Definition (A.11 transpose)`) with a $1 \times k$ row matrix (`Matrix.row`), and ${1 \times 1}$ matrices with scalars in $ℝ$ (`Definition (A.11 matrix)`), so for $x, y \in ℝ^{k}$ the product $x^{\prime}y = \sum _ {j=1}^{k} x _ {j}y _ {j} \in ℝ$ is the Euclidean inner product (`dotProduct`; `Definition (A.11 inner product)`) whereas $xy^{\prime} = [x _ {i}y _ {j}] _ {1 \le i,j \le k} \in ℝ^{k \times k}$ is the rank-at-most-one outer-product matrix (`Matrix.vecMulVec`), with $(𝑨𝑩)^{\prime} = 𝑩^{\prime}𝑨^{\prime}$ for conformable matrices. Crucially for multivariate calculus, delta-method, and Cramér-Rao formulas across the book, for scalar $g : ℝ^{k} \to ℝ$ the gradient $\frac{\partial}{\partial\theta}g(\theta) \in ℝ^{k \times 1}$ is a column vector (`Definition (10.7 likelihood score)`) and $\frac{\partial}{\partial\theta^{\prime}}g(\theta) = \bigl(\frac{\partial}{\partial\theta}g(\theta)\bigr)^{\prime} \in ℝ^{1 \times k}$ (`hansen_2022_econometrics :: Definition (A.20 vector derivative)`), whereas for vector-valued $h : ℝ^{\ell} \to ℝ^{k}$ Hansen defines $𝑯(u) = \frac{\partial}{\partial u}h(u)^{\prime} \in ℝ^{\ell \times k}$ with $(a, j)$ entry $\partial h _ {j}(u)/\partial u _ {a}$ (`Theorem 8.8`, `Theorem 8.9`, `Definition (10.11 transformation Jacobian)`), which is the transpose of the standard $k \times \ell$ Fréchet Jacobian $\mathrm{D}h(u) = \frac{\partial}{\partial u^{\prime}}h(u)$ (`fderiv ℝ h u` in `Mathlib`; Magnus and Neudecker (2019, Definition 9.1)), so first-order expansions and asymptotic covariances take the transposed forms $𝑯(\theta)^{\prime}(\widehat{\theta} - \theta)$ and $𝑯^{\prime}𝑽𝑯$. Formalization must also disambiguate overloaded typography by type: lower-case italics ($x$) denote both scalars in $ℝ$ and column vectors in $ℝ^{k}$, upper-case italics ($X$) denote both scalar random variables and column-valued random vectors (while upper-case bold $𝑨$ denotes deterministic or random matrices), and prime ($^{\prime}$) denotes both `Matrix.transpose` and univariate derivatives $g^{\prime}(x)$ (`Definition A.13`). Measure-theoretically, on an underlying probability space $(\Omega, ℱ, ℙ)$, a random variable or vector $X$ is an $(ℱ, ℬ(ℝ^{k}))$-measurable map $X : \Omega \to ℝ^{k}$, and an estimator $\widehat{\theta}$, $\widetilde{\theta}$, or $\overline{\theta}$ based on $(X _ {1}, \dots, X _ {n})$ is a Borel-measurable map on the sample space taking values in $ℝ^{p}$ (or the parameter space $\Theta \subseteq ℝ^{p}$, extended measurably on finite-sample events where sample moment or Hessian matrices are singular whenever matrix inversion is invoked).

**Note.** Source passage: Notation/Notation.md, lines 3-37; manuscript p. xiii.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
