[Econometrics: records](../README.md) / [`ch11`](README.md)

### Definition (11.2 multivariate regression system)

**Depends on:** none

**Statement.**
A univariate linear regression equation equals $Y=X^{\prime} \beta+e$ where $Y$ is scalar and $X$ is a vector. **Multivariate regression** is a system of $m$ linear regressions, and equals

$$
    Y _ {j}=X _ {j}^{\prime} \beta _ {j}+e _ {j} \qquad (11.1)
$$

for $j=1, \ldots, m$. Here we use the subscript $j$ to denote the $j^{t h}$ dependent variable, not the $i^{t h}$ individual. As an example, $Y _ {j}$ could be expenditures by a household on good category $j$ (e.g., food, housing, transportation, clothing, recreation). The regressor vectors $X _ {j}$ are $k _ {j} \times 1$ and $e _ {j}$ is an error. The coefficient vectors $\beta _ {j}$ are $k _ {j} \times 1$. The total number of coefficients are $\bar{k}=\sum _ {j=1}^{m} k _ {j}$. The regressors can be common across $j$ or can vary across $j$. In the household expenditure example the regressors $X _ {j}$ are typically common across $j$, and include variables such as household income, number and ages of family members, and demographic characteristics. The regression system specializes to univariate regression when $m=1$.

Define the $m \times 1$ error vector $e=\left(e _ {1}, \ldots, e _ {m}\right)^{\prime}$ and its $m \times m$ covariance matrix $\Sigma=𝔼\left[e e^{\prime}\right]$. The diagonal elements are the variances of the errors $e _ {j}$ and the off-diagonals are the covariances across variables.

We can group the $m$ equations (11.1) into a single equation as follows. Let $Y=\left(Y _ {1}, \ldots, Y _ {m}\right)^{\prime}$ be the $m \times 1$ vector of dependent variables. Define the $m \times \bar{k}$ matrix of regressors

$$
    \bar{X}=\left(\begin{array}{cccc}
    X _ {1}^{\prime} & 0 & \cdots & 0 \cr
    \vdots & X _ {2}^{\prime} & & \vdots \cr
    0 & 0 & \cdots & X _ {m}^{\prime}
    \end{array}\right)
$$

and the $\bar{k} \times 1$ stacked coefficient vector

$$
    \beta=\left(\begin{array}{c}
    \beta _ {1} \cr
    \vdots \cr
    \beta _ {m}
    \end{array}\right) .
$$

The $m$ regression equations can be jointly written as

$$
    Y=\bar{X} \beta+e . \qquad (11.2)
$$

This is a system of $m$ equations.

For $n$ observations the joint system can be written in matrix notation by stacking. Define

$$
    𝒀=\left(\begin{array}{c}
    Y _ {1} \cr
    \vdots \cr
    Y _ {n}
    \end{array}\right), \quad 𝒆=\left(\begin{array}{c}
    e _ {1} \cr
    \vdots \cr
    e _ {n}
    \end{array}\right), \quad \overline{𝑿}=\left(\begin{array}{c}
    \bar{X} _ {1} \cr
    \vdots \cr
    \bar{X} _ {n}
    \end{array}\right)
$$

which are $m n \times 1, m n \times 1$, and $m n \times \bar{k}$, respectively. The system can be written as $𝒀=\overline{𝑿} \beta+𝒆$.

**Note (addendum).** Mathematical completion: On a probability space $(\Omega, ℱ, ℙ)$, let $(Y, X _ {1}, \dots, X _ {m})$ be Borel measurable taking values in $ℝ^{m} \times \prod _ {j=1}^{m}ℝ^{k _ {j}}$ ($\bar{k} = \sum _ {j=1}^{m}k _ {j}$). Existence of the $m \times m$ error second-moment matrix $\Sigma = 𝔼[ee^{\prime}]$ requires $𝔼\Vert e\Vert^{2} = \sum _ {j=1}^{m}𝔼[e _ {j}^{2}] \lt \infty$ (${\Sigma \ge 0}$ symmetric positive semidefinite), and interpreting $\Sigma$ as $\mathop{\mathrm{var}}\nolimits[e]$ additionally requires $𝔼[e] = 0$ (which holds when each $X _ {j}$ contains a constant and (11.1) is a projection or linear CEF). Note the observation-first stacking convention $𝒀 = (Y _ {1}^{\prime}, \dots, Y _ {n}^{\prime})^{\prime} \in ℝ^{mn}$ (which groups the $m$ equations within each observation $i = 1, \dots, n$), as opposed to equation-first stacking $𝒀 _ {\mathrm{eq}} := (𝒚 _ {(1)}^{\prime}, \dots, 𝒚 _ {(m)}^{\prime})^{\prime} \in ℝ^{mn}$: the two orderings are related by the orthogonal $mn \times mn$ commutation matrix $𝑲 _ {n m}$ ($𝒀 = 𝑲 _ {nm}𝒀 _ {\mathrm{eq}}$, $𝑲 _ {nm}^{\prime}𝑲 _ {nm} = 𝑰 _ {mn}$; Horn and Johnson (1991, Theorem 4.3.8) and Magnus and Neudecker (2019, Section 3.7)).

**Note.** Section 11.1 also refers to multivariate regression as systems of regression equations. The individual-equation regression notation Y = X'beta + e follows Chapter 2. Section 11.2 Regression Systems. Source passage: Ch_11/Ch_11.md, lines 15-71; manuscript p. 307-308.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (1991). Topics in Matrix Analysis. Cambridge University Press. · [DOI 10.1017/CBO9780511840371](https://doi.org/10.1017/CBO9780511840371) · ISBN 0-521-30587-X (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
