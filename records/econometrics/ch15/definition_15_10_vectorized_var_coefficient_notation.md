[Econometrics: records](../README.md) / [`ch15`](README.md)

### Definition (15.10 vectorized VAR coefficient notation)

**Depends on:** Definition (15.8 VAR multivariate regression notation), Definition (15.9 VAR least squares estimator)

**Statement.**
Set

$$
    a=\mathop{\mathrm{vec}}\nolimits(𝑨)=\left(\begin{array}{c}
    a _ {1} \cr
    \vdots \cr
    a _ {m}
    \end{array}\right), \quad \hat{a}=\mathop{\mathrm{vec}}\nolimits(\widehat{𝑨})=\left(\begin{array}{c}
    \widehat{a} _ {1} \cr
    \vdots \cr
    \widehat{a} _ {m}
    \end{array}\right) .
$$

**Note (addendum).** Mathematical completion: Here $a = \mathop{\mathrm{vec}}\nolimits(𝑨) = (a _ 1^{\prime}, \dots, a _ m^{\prime})^{\prime} \in ℝ^{m(mp+1)}$ stacks $𝑨 \in ℝ^{(mp+1) \times m}$ *equation by equation* (each $a _ j \in ℝ^{mp+1}$ holds the intercept and $p$ lag blocks of equation $j$), matching Chapter 11 and producing Kronecker variances of the form $\Sigma \otimes 𝑸^{-1}$. By contrast, Lütkepohl (2005, Section 3.2.1) stacks the transposed $m \times (mp + 1)$ matrix $𝑨^{\prime} = [a _ 0, 𝑨 _ 1, \dots, 𝑨 _ p]$ columnwise as $\beta := \mathop{\mathrm{vec}}\nolimits(𝑨^{\prime}) \in ℝ^{m(mp+1)}$; the two parameterizations are linked by the orthogonal commutation matrix $\beta = 𝑲 _ {mp+1,m}a$ (Magnus and Neudecker (2019, Section 3.7)), which reverses the Kronecker factors via $𝑲 _ {mp+1,m}(\Sigma \otimes 𝑸^{-1})𝑲 _ {mp+1,m}^{\prime} = 𝑸^{-1} \otimes \Sigma$.

**Note.** Section 15.10 Asymptotic Distribution. Source passage: Ch_15/Ch_15.md, lines 354-366; manuscript p. 519.

**Note (references).** (1) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
