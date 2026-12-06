[Econometrics: records](../README.md) / [`ch11`](../ch11.md) / part 1 of 6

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

---

### Definition (11.2 multivariate regression with common regressors)

**Depends on:** Definition (11.2 multivariate regression system)

**Statement.**
In many applications the regressor vectors $X _ {j}$ are common across the variables $j$, so $X _ {j}=X$ and $k _ {j}=k$. By this we mean that the same variables enter each equation with no exclusion restrictions. Several important simplifications occur in this context. One is that we can write (11.2) using the notation

$$
    Y=𝑩^{\prime} X+e \qquad (11.3)
$$

where $𝑩=\left(\beta _ {1}, \beta _ {2}, \cdots, \beta _ {m}\right)$ is $k \times m$. Another is that we can write the joint system of observations in the $n \times m$ matrix notation $𝒀=𝑿 𝑩+𝑬$ where

$$
    𝒀=\left(\begin{array}{c}
    Y _ {1}^{\prime} \cr
    \vdots \cr
    Y _ {n}^{\prime}
    \end{array}\right), \quad 𝑬=\left(\begin{array}{c}
    e _ {1}^{\prime} \cr
    \vdots \cr
    e _ {n}^{\prime}
    \end{array}\right), \quad 𝑿=\left(\begin{array}{c}
    X _ {1}^{\prime} \cr
    \vdots \cr
    X _ {n}^{\prime}
    \end{array}\right) .
$$

Another convenient implication of common regressors is that we have the simplification

$$
    \bar{X}=\left(\begin{array}{cccc}
    X^{\prime} & 0 & \cdots & 0 \cr
    0 & X^{\prime} & & 0 \cr
    \vdots & \vdots & & \vdots \cr
    0 & 0 & \cdots & X^{\prime}
    \end{array}\right)=𝑰 _ {m} \otimes X^{\prime}
$$

where ⊗ is the Kronecker product (see Appendix A.21).

**Referenced equations:**

$$
    Y=\bar{X} \beta+e . \qquad (11.2)
$$

**Note (addendum).** Mathematical completion: Distinguish the $n \times m$ data matrix $𝒀 _ {\mathrm{mat}} := [Y _ {1}, \dots, Y _ {n}]^{\prime}$ introduced here from the $mn \times 1$ observation-stacked vector $𝒀 _ {\mathrm{vec}} := (Y _ {1}^{\prime}, \dots, Y _ {n}^{\prime})^{\prime}$ of `Definition (11.2 multivariate regression system)` (both printed as $𝒀$). Using $\beta = (\beta _ {1}^{\prime}, \dots, \beta _ {m}^{\prime})^{\prime} = \mathop{\mathrm{vec}}\nolimits(𝑩)$ where $𝑩 = [\beta _ {1}, \dots, \beta _ {m}] \in ℝ^{k \times m}$ and `Theorem A.7` part 9 ($\mathop{\mathrm{vec}}\nolimits(𝑨𝑩𝑪) = (𝑪^{\prime} \otimes 𝑨)\mathop{\mathrm{vec}}\nolimits(𝑩)$; Magnus and Neudecker (2019, Theorem 2.2)), each observation satisfies $\bar{X} _ {i}\beta = (𝑰 _ {m} \otimes X _ {i}^{\prime})\mathop{\mathrm{vec}}\nolimits(𝑩) = \mathop{\mathrm{vec}}\nolimits(X _ {i}^{\prime}𝑩𝑰 _ {m}) = 𝑩^{\prime}X _ {i}$, while vectorizing $𝒀 _ {\mathrm{mat}} = 𝑿𝑩 + 𝑬$ columnwise gives $\mathop{\mathrm{vec}}\nolimits(𝒀 _ {\mathrm{mat}}) = (𝑰 _ {m} \otimes 𝑿)\beta + \mathop{\mathrm{vec}}\nolimits(𝑬)$ and rowwise gives $𝒀 _ {\mathrm{vec}} = \mathop{\mathrm{vec}}\nolimits(𝒀 _ {\mathrm{mat}}^{\prime}) = (𝑿 \otimes 𝑰 _ {m})\mathop{\mathrm{vec}}\nolimits(𝑩^{\prime}) + \mathop{\mathrm{vec}}\nolimits(𝑬^{\prime}) = \overline{𝑿}\beta + 𝒆$ with $\overline{𝑿} = [(𝑰 _ {m} \otimes X _ {1}), \dots, (𝑰 _ {m} \otimes X _ {n})]^{\prime}$.

**Note.** Appendix A.21 defines the Kronecker product used in the stacked regressor identity. Cross-part links recorded by the extractor: Theorem A.7 (mentioned; a Definition does not depend on a result). Section 11.2 Regression Systems. Source passage: Ch_11/Ch_11.md, lines 73-108; manuscript p. 308.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Definition (11.3 systems least squares estimator)

**Depends on:** Definition (11.2 multivariate regression system)

**Statement.**
The equations (11.1) can be estimated by least squares. This takes the form

$$
    \widehat{\beta} _ {j}=\left(\sum _ {i=1}^{n} X _ {j i} X _ {j i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {j i} Y _ {j i}\right) .
$$

An estimator of $\beta$ is the stacked vector

$$
    \widehat{\beta}=\left(\begin{array}{c}
    \widehat{\beta} _ {1} \cr
    \vdots \cr
    \widehat{\beta} _ {m}
    \end{array}\right) .
$$

**Referenced equations:**

$$
    Y _ {j}=X _ {j}^{\prime} \beta _ {j}+e _ {j} \qquad (11.1)
$$

**Note (addendum).** Mathematical completion: Classical algebraic well-posedness of $\widehat{\beta}$ requires every equation-specific Gram matrix $𝑺 _ {jj} := \sum _ {i=1}^{n}X _ {ji}X _ {ji}^{\prime} \in ℝ^{k _ {j} \times k _ {j}}$ to be nonsingular (equivalently $𝑺 _ {jj} \gt 0$, i.e., $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {j}) = k _ {j}$, which necessitates $n \ge \max _ {1 \le j \le m} k _ {j}$). In Lean 4 / `Mathlib` / `StatLean`, defining $\widehat{\beta} _ {j} : \Omega \to ℝ^{k _ {j}}$ via a Borel-measurable total matrix inverse (`Matrix.inv` returning ${0}$ on singular matrices, or the Moore–Penrose pseudoinverse) ensures $\widehat{\beta}$ is an everywhere-defined measurable random vector that coincides with the classical formula on the event $\bigcap _ {j=1}^{m}\lbrace\mathop{\mathrm{rank}}\nolimits(𝑿 _ {j}) = k _ {j}\rbrace$ (whose probability tends to ${1}$ under equation-by-equation `Assumption 7.1`).

**Note.** In Stata, equation-by-equation multivariate least squares is implemented with the mvreg command. Section 11.3 Least Squares Estimator. Source passage: Ch_11/Ch_11.md, lines 112-126; manuscript p. 308.

---

### Result (11.3 matrix representation of systems least squares)

**Depends on:** Definition (11.2 multivariate regression system), Definition (11.3 systems least squares estimator)

**Regime.** Deterministic sample algebra with nonsingular equation-by-equation regressor cross-product matrices; no moment condition.

**Delivers.** Equivalence between stacked equation-by-equation OLS and the block-matrix systems OLS formula (11.4).

**Statement.**
We can alternatively write this estimator using the systems notation

$$
    \widehat{\beta}=\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} 𝒀\right)=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} Y _ {i}\right) . \qquad (11.4)
$$

**Proof.**
To see this, observe that

$$
    \begin{aligned}
    \overline{𝑿}^{\prime} \overline{𝑿} & =\left(\begin{array}{ccc}
    \bar{X} _ {1}^{\prime} & \cdots & \bar{X} _ {n}^{\prime}
    \end{array}\right)\left(\begin{array}{c}
    \bar{X} _ {1} \cr
    \vdots \cr
    \bar{X} _ {n}
    \end{array}\right) \cr
    & =\sum _ {i=1}^{n} \bar{X} _ {i}^{\prime} \bar{X} _ {i} \cr
    & =\sum _ {i=1}^{n}\left(\begin{array}{cccc}
    X _ {1 i} & 0 & \cdots & 0 \cr
    \vdots & X _ {2 i} & & \vdots \cr
    0 & 0 & \cdots & X _ {m i}
    \end{array}\right)\left(\begin{array}{cccc}
    X _ {1 i}^{\prime} & 0 & \cdots & 0 \cr
    \vdots & X _ {2 i}^{\prime} & & \vdots \cr
    0 & 0 & \cdots & X _ {m i}^{\prime}
    \end{array}\right) \cr
    & =\left(\begin{array}{cccc}
    \sum _ {i=1}^{n} X _ {1 i} X _ {1 i}^{\prime} & 0 & \cdots & 0 \cr
    \vdots & \sum _ {i=1}^{n} X _ {2 i} X _ {2 i}^{\prime} & & \vdots \cr
    0 & 0 & \cdots & \sum _ {i=1}^{n} X _ {m i} X _ {m i}^{\prime}
    \end{array}\right)
    \end{aligned}
$$

and

$$
    \begin{aligned}
    \overline{𝑿}^{\prime} 𝒀 & =\left(\begin{array}{ccc}
    \bar{X} _ {1}^{\prime} & \cdots & \bar{X} _ {n}^{\prime}
    \end{array}\right)\left(\begin{array}{c}
    Y _ {1} \cr
    \vdots \cr
    Y _ {n}
    \end{array}\right) \cr
    & =\sum _ {i=1}^{n} \bar{X} _ {i}^{\prime} Y _ {i} \cr
    & =\sum _ {i=1}^{n}\left(\begin{array}{cccc}
    X _ {1 i} & 0 & \cdots & 0 \cr
    \vdots & X _ {2 i} & & \vdots \cr
    0 & 0 & \cdots & X _ {m i}
    \end{array}\right)\left(\begin{array}{c}
    Y _ {1 i} \cr
    \vdots \cr
    Y _ {m i}
    \end{array}\right) \cr
    & =\left(\begin{array}{c}
    \sum _ {i=1}^{n} X _ {1 i} Y _ {1 i} \cr
    \vdots \cr
    \sum _ {i=1}^{n} X _ {m i} Y _ {m i}
    \end{array}\right) .
    \end{aligned}
$$

Hence

$$
    \begin{aligned}
    \left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} 𝒀\right) & =\left(\sum _ {i=1}^{n} \bar{X} _ {i} \bar{X} _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} \bar{X} _ {i} Y _ {i}\right) \cr
    & =\left(\begin{array}{c}
    \left(\sum _ {i=1}^{n} X _ {1 i} X _ {1 i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {1 i} Y _ {1 i}\right) \cr
    \vdots \cr
    \left(\sum _ {i=1}^{n} X _ {m i} X _ {m i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {m i} Y _ {m i}\right)
    \end{array}\right) \cr
    & =\widehat{\beta}
    \end{aligned}
$$

as claimed.

**Note (printed slip).** In the first line after 'Hence' in the derivation, the summands are printed as $\bar{X} _ {i}\bar{X} _ {i}^{\prime}$ and $\bar{X} _ {i}Y _ {i}$; read $\bar{X} _ {i}^{\prime}\bar{X} _ {i}$ and $\bar{X} _ {i}^{\prime}Y _ {i}$ as in (11.4).

**Note (addendum).** Mathematical completion: Assume deterministically that $𝑺 _ {jj} := \sum _ {i=1}^{n}X _ {ji}X _ {ji}^{\prime} \in ℝ^{k _ {j} \times k _ {j}}$ is nonsingular for every $j = 1, \dots, m$ (if $\det(𝑺 _ {j _ {0}j _ {0}}) = 0$ for some $j _ {0}$, e.g. $X _ {j _ {0}i} = 0$ for all $i$, then $\overline{𝑿}^{\prime}\overline{𝑿} = \mathop{\mathrm{diag}}\nolimits(𝑺 _ {11}, \dots, 𝑺 _ {mm})$ has $\det(\overline{𝑿}^{\prime}\overline{𝑿}) = \prod _ {j=1}^{m}\det(𝑺 _ {jj}) = 0$ by `Theorem A.1` part 6 and $(\overline{𝑿}^{\prime}\overline{𝑿})^{-1}$ fails to exist). To justify the blockwise inversion step in the final display (after correcting the printed transposes to $\bar{X} _ {i}^{\prime}\bar{X} _ {i}$ and $\bar{X} _ {i}^{\prime}Y _ {i}$), direct block multiplication gives $\mathop{\mathrm{diag}}\nolimits(𝑺 _ {11}, \dots, 𝑺 _ {mm})\mathop{\mathrm{diag}}\nolimits(𝑺 _ {11}^{-1}, \dots, 𝑺 _ {mm}^{-1}) = \mathop{\mathrm{diag}}\nolimits(𝑰 _ {k _ {1}}, \dots, 𝑰 _ {k _ {m}}) = 𝑰 _ {\bar{k}}$, so by uniqueness of matrix inverses (`Result (A.6 basic properties of matrix inverses)`) $(\overline{𝑿}^{\prime}\overline{𝑿})^{-1} = \mathop{\mathrm{diag}}\nolimits(𝑺 _ {11}^{-1}, \dots, 𝑺 _ {mm}^{-1})$; multiplying against the stacked vector $\overline{𝑿}^{\prime}𝒀 = ((\sum _ {i=1}^{n}X _ {1i}Y _ {1i})^{\prime}, \dots, (\sum _ {i=1}^{n}X _ {mi}Y _ {mi})^{\prime})^{\prime}$ yields $\widehat{\beta}$ identically, matching the separable sum-of-squares decomposition $\sum _ {i=1}^{n}\Vert Y _ {i} - \bar{X} _ {i}b\Vert^{2} = \sum _ {j=1}^{m}\sum _ {i=1}^{n}(Y _ {ji} - X _ {ji}^{\prime}b _ {j})^{2}$.

**Note.** The block-matrix verification follows immediately after (11.4), expanding both cross-product factors and inverting blockwise. Section 11.3 Least Squares Estimator. Source passage: Ch_11/Ch_11.md, lines 128-132; proof lines 134-206; manuscript p. 309.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L264-L319)

---

### Definition (11.3 systems residual vector and error covariance estimator)

**Depends on:** Definition (11.2 multivariate regression system), Definition (11.3 systems least squares estimator)

**Statement.**
The $m \times 1$ residual vector for the $i^{t h}$ observation is $\widehat{e} _ {i}=Y _ {i}-\overline{𝑿} _ {i}^{\prime} \widehat{\beta}$. The least squares estimator of the $m \times m$ error covariance matrix is

$$
    \widehat{\Sigma}=\frac{1}{n} \sum _ {i=1}^{n} \widehat{e} _ {i} \widehat{e} _ {i}^{\prime} . \qquad (11.5)
$$

**Note (printed slip).** The observation-level residual vector is printed as $\widehat{e} _ {i}=Y _ {i}-\overline{𝑿} _ {i}^{\prime}\widehat{\beta}$; read $\widehat{e} _ {i}=Y _ {i}-\bar{X} _ {i}\widehat{\beta}$ since $\bar{X} _ {i}$ is $m\times\bar{k}$ and $\widehat{\beta}$ is $\bar{k}\times 1$.

**Note (addendum).** Mathematical completion: Writing $\widehat{e} _ {i} = Y _ {i} - \bar{X} _ {i}\widehat{\beta}$ (per the printed-slip correction) and stacking $\widehat{𝑬} := [\widehat{e} _ {1}, \dots, \widehat{e} _ {n}]^{\prime} \in ℝ^{n \times m}$ whose $j$-th column is $𝑴 _ {𝑿 _ {j}}𝒚 _ {(j)}$ ($𝑴 _ {𝑿 _ {j}} = 𝑰 _ {n} - 𝑿 _ {j}(𝑿 _ {j}^{\prime}𝑿 _ {j})^{-1}𝑿 _ {j}^{\prime}$), the covariance estimator $\widehat{\Sigma} = \frac{1}{n}\sum _ {i=1}^{n}\widehat{e} _ {i}\widehat{e} _ {i}^{\prime} = \frac{1}{n}\widehat{𝑬}^{\prime}\widehat{𝑬} \ge 0$ is always symmetric positive semidefinite for every sample realization (unlike $\text{unequal-}k _ {j}$ degrees-of-freedom-adjusted estimators $\widetilde{\sigma} _ {j\ell} = ((n - k _ {j})(n - k _ {\ell}))^{-1/2}\sum _ {i=1}^{n}\widehat{e} _ {ji}\widehat{e} _ {\ell i}$ considered in Zellner (1962), which can fail to be positive semidefinite when $k _ {j} \ne k _ {\ell}$). Moreover, since each residual column $\widehat{𝒆} _ {(j)}$ is orthogonal to $\mathop{\mathrm{col}}\nolimits(𝑿 _ {j}) \supseteq 𝒞 := \bigcap _ {\ell=1}^{m}\mathop{\mathrm{col}}\nolimits(𝑿 _ {\ell})$, $\mathop{\mathrm{dim}}\nolimits(\mathop{\mathrm{col}}\nolimits(\widehat{𝑬})) \le \min(m, n - \mathop{\mathrm{dim}}\nolimits 𝒞)$ (so $\mathop{\mathrm{rank}}\nolimits(\widehat{\Sigma}) \le \min(m, n - k)$ under common regressors), and strict positive definiteness $\widehat{\Sigma} \gt 0$—required for SUR inversion in (11.18)—necessitates $n \ge m + \mathop{\mathrm{dim}}\nolimits 𝒞$ (so $n \ge m + k$ under common regressors, whereas with different regressors $n \lt m + \min _ {j}k _ {j}$ is possible: $n = m = 2$, $𝑿 _ {1} = (1, 0)'$ and $𝑿 _ {2} = (0, 1)'$ give nonzero orthogonal residual columns $\widehat{𝒆} _ {(1)} \propto (0, 1)'$ and $\widehat{𝒆} _ {(2)} \propto (1, 0)'$, so $\widehat{\Sigma} \gt 0$ a.s. for continuously distributed outcomes).

**Note.** Section 11.3 Least Squares Estimator. Source passage: Ch_11/Ch_11.md, lines 208-212; manuscript p. 310.

**Note (references).** (1) Zellner, Arnold (1962): “An efficient method of estimating seemingly unrelated regressions, and tests for aggregation bias,” *Journal of the American Statistical Association*, 57, 348-368. · [DOI 10.1080/01621459.1962.10480664](https://doi.org/10.1080/01621459.1962.10480664)

---

### Definition (11.3 matrix least squares estimator with common regressors)

**Depends on:** Definition (11.2 multivariate regression with common regressors), Definition (11.3 systems least squares estimator)

**Statement.**
In the case of common regressors, the least squares coefficients can be written as

$$
    \widehat{\beta} _ {j}=\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)^{-1}\left(\sum _ {i=1}^{n} X _ {i} Y _ {j i}\right)
$$

and

$$
    \widehat{𝑩}=\left(\widehat{\beta} _ {1}, \widehat{\beta} _ {2}, \cdots, \widehat{\beta} _ {m}\right)=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right) . \qquad (11.6)
$$

**Note (addendum).** Mathematical completion: Requires $𝑿^{\prime}𝑿 = \sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime} \gt 0$ ($\mathop{\mathrm{rank}}\nolimits(𝑿) = k \le n$). Consistency between the matrix formula (11.6) and the stacked vector estimator $\widehat{\beta}$ follows from `Theorem A.7` part 9 (Magnus and Neudecker (2019, Theorem 2.2)): $\mathop{\mathrm{vec}}\nolimits(\widehat{𝑩}) = \mathop{\mathrm{vec}}\nolimits((𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀 _ {\mathrm{mat}}𝑰 _ {m}) = (𝑰 _ {m} \otimes (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime})\mathop{\mathrm{vec}}\nolimits(𝒀 _ {\mathrm{mat}}) = (\widehat{\beta} _ {1}^{\prime}, \dots, \widehat{\beta} _ {m}^{\prime})^{\prime} = \widehat{\beta}$, and the associated residual covariance estimator (11.5) simplifies to $\widehat{\Sigma} = \frac{1}{n}𝒀 _ {\mathrm{mat}}^{\prime}(𝑰 _ {n} - 𝑿(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime})𝒀 _ {\mathrm{mat}}$.

**Note.** Section 11.3 Least Squares Estimator. Source passage: Ch_11/Ch_11.md, lines 214-224; manuscript p. 310.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

---

### Result (11.4 finite-sample expectation and variance of systems least squares)

**Depends on:** Definition (11.2 multivariate regression system), Definition (11.2 multivariate regression with common regressors), Result (11.3 matrix representation of systems least squares), Theorem A.7

**Regime.** Mutually independent observations; conditional mean-zero errors E[e &#124; X] = 0 (11.7); nonsingular stacked regressor design; optional common regressors and conditional homoskedasticity E[ee' &#124; X] = Sigma (11.8).

**Delivers.** Exact conditional unbiasedness E[beta_hat &#124; X] = beta and exact conditional variance formulas for systems OLS under general heteroskedasticity, common regressors, conditional homoskedasticity, and both.

**Statement.**
We can calculate the finite-sample expectation and variance of $\widehat{\beta}$ under the conditional expectation assumption

$$
    𝔼[e \mid X]=0 \qquad (11.7)
$$

where $X$ is the union of the regressors $X _ {j}$. Equation (11.7) is equivalent to $𝔼\left\lfloor Y _ {j} \mid X\right\rfloor=X _ {j}^{\prime} \beta _ {j}$, which means that the regression model is correctly specified.

Taking conditional expectations we find $𝔼[\widehat{\beta} \mid 𝑿]=\beta$. Consequently, systems least squares is unbiased under correct specification.

It follows that

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \Sigma _ {i} \bar{X} _ {i}\right)\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} .
$$

When the regressors are common so that $\bar{X} _ {i}=𝑰 _ {m} \otimes X _ {i}^{\prime}$ then the covariance matrix can be written as

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\left(𝑰 _ {m} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right)\left(\sum _ {i=1}^{n}\left(\Sigma _ {i} \otimes X _ {i} X _ {i}^{\prime}\right)\right)\left(𝑰 _ {m} \otimes\left(𝑿^{\prime} 𝑿\right)^{-1}\right) .
$$

If the errors are conditionally homoskedastic

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

then the covariance matrix simplifies to

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \Sigma \bar{X} _ {i}\right)\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1} .
$$

If both simplifications (common regressors and conditional homoskedasticity) hold then we have the considerable simplication

$$
    \mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿]=\Sigma \otimes\left(𝑿^{\prime} 𝑿\right)^{-1} .
$$

**Proof.**
We can center the estimator as

$$
    \widehat{\beta}-\beta=\left(\overline{𝑿}^{\prime} \overline{𝑿}\right)^{-1}\left(\overline{𝑿}^{\prime} 𝒆\right)=\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} \bar{X} _ {i}\right)^{-1}\left(\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} e _ {i}\right) .
$$

To compute the variance of the estimator, define the conditional covariance matrix of the errors of the $i^{t h}$ observation $𝔼\left[e _ {i} e _ {i}^{\prime} \mid X _ {i}\right]=\Sigma _ {i}$ which in general is a function of $X _ {i}$. If the observations are mutually independent then

$$
    𝔼\left[𝒆 𝒆^{\prime} \mid 𝑿\right]=𝔼\left[\left.\left(\begin{array}{cccc}
    e _ {1} e _ {1}^{\prime} & e _ {1} e _ {2}^{\prime} & \cdots & e _ {1} e _ {n}^{\prime} \cr
    \vdots & \ddots & & \vdots \cr
    e _ {n} e _ {1}^{\prime} & e _ {n} e _ {2}^{\prime} & \cdots & e _ {n} e _ {n}^{\prime}
    \end{array}\right) \right\rvert\thinspace 𝑿\right]=\left(\begin{array}{cccc}
    \Sigma _ {1} & 0 & \cdots & 0 \cr
    \vdots & \ddots & & \vdots \cr
    0 & 0 & \cdots & \Sigma _ {n}
    \end{array}\right) .
$$

Also, by independence across observations,

$$
    \mathop{\mathrm{var}}\nolimits\left[\sum _ {i=1}^{n} \mkern0mu \bar{X} _ {i}^{\prime} e _ {i} \mid 𝑿\right]=\sum _ {i=1}^{n} \mathop{\mathrm{var}}\nolimits\left[\bar{X} _ {i}^{\prime} e _ {i} \mid X _ {i}\right]=\sum _ {i=1}^{n} \bar{X} _ {i}^{\prime} \Sigma _ {i} \bar{X} _ {i} .
$$

**Note (printed slip).** Following (11.7), the conditional expectation is printed with floor delimiters as $𝔼\lfloor Y _ {j}\mid X\rfloor=X _ {j}^{\prime}\beta _ {j}$; read $𝔼[Y _ {j}\mid X]=X _ {j}^{\prime}\beta _ {j}$.

**Note (addendum).** Mathematical completion: Let $𝑿 _ {\mathrm{all}} := (X _ {1i}, \dots, X _ {mi}) _ {i=1}^{n}$ denote the full-sample regressor array, and evaluate conditional moments on the $\sigma(𝑿 _ {\mathrm{all}})$-measurable event $A _ {n} := \lbrace\overline{𝑿}^{\prime}\overline{𝑿} \gt 0\rbrace$ (assumed to have $ℙ(A _ {n}) = 1$, or interpret conditional expectations on $A _ {n}$). (1) *Hypotheses and counterexample*: Conditional unbiasedness $𝔼[\widehat{\beta} \mid 𝑿 _ {\mathrm{all}}] = \beta$ requires $𝔼[\Vert e _ {i}\Vert \mid 𝑿 _ {\mathrm{all}}] \lt \infty$ a.s. and full-sample strict exogeneity $𝔼[e _ {i} \mid 𝑿 _ {\mathrm{all}}] = 0$ a.s. for all $i = 1, \dots, n$, which follows from single-observation (11.7) $𝔼[e _ {i} \mid X _ {i}] = 0$ when $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are mutually independent across $i$ (without cross-observation independence, single-period $𝔼[e _ {i} \mid X _ {i}] = 0$ fails to imply unbiasedness: in a scalar $\mathrm{AR}(1)$ $Y _ {i} = \beta Y _ {i-1} + e _ {i}$ with ${\vert\beta\vert \lt 1}$ and i.i.d. $e _ {i}$, $𝔼[e _ {i} \mid Y _ {i-1}] = 0$ holds yet $𝔼[\widehat{\beta} \mid 𝑿 _ {\mathrm{all}}] \ne \beta$), while the conditional variance formulas additionally require $𝔼[\Vert e _ {i}\Vert^{2} \mid X _ {i}] \lt \infty$ a.s. (2) *Omitted Kronecker derivations*: Under mutual independence across $i$, $𝔼[e _ {i}e _ {\ell}^{\prime} \mid 𝑿 _ {\mathrm{all}}] = 𝔼[e _ {i} \mid X _ {i}]𝔼[e _ {\ell}^{\prime} \mid X _ {\ell}] = 0$ for $i \ne \ell$ and $𝔼[e _ {i}e _ {i}^{\prime} \mid 𝑿 _ {\mathrm{all}}] = \Sigma _ {i}$, so $\mathop{\mathrm{var}}\nolimits[\widehat{\beta} \mid 𝑿 _ {\mathrm{all}}] = (\overline{𝑿}^{\prime}\overline{𝑿})^{-1}(\sum _ {i=1}^{n}\bar{X} _ {i}^{\prime}\Sigma _ {i}\bar{X} _ {i})(\overline{𝑿}^{\prime}\overline{𝑿})^{-1}$. When $X _ {j i} = X _ {i}$ so $\bar{X} _ {i} = 𝑰 _ {m} \otimes X _ {i}^{\prime}$, `Theorem A.7` parts 1, 2, 4, and 7 (Magnus and Neudecker (2019, eqs. (2.3), (2.6) and (2.8))) give $\overline{𝑿}^{\prime}\overline{𝑿} = \sum _ {i=1}^{n}(𝑰 _ {m} \otimes X _ {i})(𝑰 _ {m} \otimes X _ {i}^{\prime}) = 𝑰 _ {m} \otimes (𝑿^{\prime}𝑿)$, $(\overline{𝑿}^{\prime}\overline{𝑿})^{-1} = 𝑰 _ {m} \otimes (𝑿^{\prime}𝑿)^{-1}$, and $\bar{X} _ {i}^{\prime}\Sigma _ {i}\bar{X} _ {i} = (𝑰 _ {m} \otimes X _ {i})(\Sigma _ {i} \otimes 1)(𝑰 _ {m} \otimes X _ {i}^{\prime}) = \Sigma _ {i} \otimes (X _ {i}X _ {i}^{\prime})$, yielding the second variance display; if also $\Sigma _ {i} = \Sigma$, bilinearity of $\otimes$ gives $\sum _ {i=1}^{n}(\Sigma \otimes X _ {i}X _ {i}^{\prime}) = \Sigma \otimes (𝑿^{\prime}𝑿)$ and $(𝑰 _ {m} \otimes (𝑿^{\prime}𝑿)^{-1})(\Sigma \otimes 𝑿^{\prime}𝑿)(𝑰 _ {m} \otimes (𝑿^{\prime}𝑿)^{-1}) = \Sigma \otimes (𝑿^{\prime}𝑿)^{-1}$.

**Note.** Section 11.4 centers the estimator before taking conditional expectations and computes the conditional variance of the stacked score sum using mutual independence across observations. Section 11.4 Expectation and Variance of Systems Least Squares. Source passage: Ch_11/Ch_11.md, lines 230-236, 244-244, 266-294; proof lines 238-242, 246-264; manuscript p. 310-311.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L597-L1017)

---

### Definition (11.5 projection condition and asymptotic score covariance)

**Depends on:** Definition (11.2 multivariate regression system)

**Statement.**
For an asymptotic distribution it is sufficient to consider the equation-by-equation projection model in which case

$$
    𝔼\left[X _ {j} e _ {j}\right]=0 . \qquad (11.9)
$$

where

$$
    \Omega=𝔼\left[\bar{X} _ {i}^{\prime} e _ {i} e _ {i}^{\prime} \bar{X} _ {i}\right]=𝔼\left[\bar{X} _ {i}^{\prime} \Sigma _ {i} \bar{X} _ {i}\right] .
$$

The matrix $\Omega$ is the covariance matrix of the variables $X _ {j i} e _ {j i}$ across equations.

**Note (addendum).** Mathematical completion: Under finite second moments $𝔼[Y _ {j}^{2}] \lt \infty$, $𝔼\Vert X _ {j}\Vert^{2} \lt \infty$, and $𝔼[X _ {j}X _ {j}^{\prime}] \gt 0$ for each $j = 1, \dots, m$, defining $\beta _ {j} := (𝔼[X _ {j}X _ {j}^{\prime}])^{-1}𝔼[X _ {j}Y _ {j}]$ makes $e _ {j} := Y _ {j} - X _ {j}^{\prime}\beta _ {j}$ satisfy equation-by-equation orthogonality $𝔼[X _ {j}e _ {j}] = 0$ (11.9), so the $\bar{k} \times 1$ stacked score $s _ {i} := \bar{X} _ {i}^{\prime}e _ {i} = (X _ {1i}^{\prime}e _ {1i}, \dots, X _ {mi}^{\prime}e _ {mi})^{\prime}$ has $𝔼[s _ {i}] = 0$ without requiring cross-equation orthogonality $𝔼[X _ {ji}e _ {\ell i}] = 0$ ($j \ne \ell$). Existence of $\Omega = 𝔼[s _ {i}s _ {i}^{\prime}] = 𝔼[\bar{X} _ {i}^{\prime}e _ {i}e _ {i}^{\prime}\bar{X} _ {i}]$ (whose $(j, \ell)$ block is $𝔼[e _ {ji}e _ {\ell i}X _ {ji}X _ {\ell i}^{\prime}]$) holds under finite fourth moments $\max _ {j}𝔼[Y _ {ji}^{4}] \lt \infty$ and $\max _ {j}𝔼\Vert X _ {ji}\Vert^{4} \lt \infty$. Note also a subtle distinction in the second equality $𝔼[\bar{X} _ {i}^{\prime}e _ {i}e _ {i}^{\prime}\bar{X} _ {i}] = 𝔼[\bar{X} _ {i}^{\prime}\Sigma _ {i}\bar{X} _ {i}]$: by `Theorem 2.3`, this holds whenever $\Sigma _ {i} := 𝔼[e _ {i}e _ {i}^{\prime} \mid X _ {i}]$ is conditioned on the *union* $X _ {i} = (X _ {1i}, \dots, X _ {mi})$, where under mere projection (11.9) $\Sigma _ {i}$ is the conditional second-moment matrix of $e _ {i}$ (which coincides with $\mathop{\mathrm{var}}\nolimits[e _ {i} \mid X _ {i}]$ when $𝔼[e _ {i} \mid X _ {i}] = 0$).

**Note.** Section 11.4 defines the observation-level conditional error covariance matrix Sigma_i = E[e_i e_i' &#124; X_i]. Section 11.5 Asymptotic Distribution. Source passage: Ch_11/Ch_11.md, lines 298-302, 322-328; manuscript p. 311.

---

### Result (11.5 simplifications of asymptotic score covariance)

**Depends on:** Definition (11.2 multivariate regression with common regressors), Result (11.4 finite-sample expectation and variance of systems least squares), Definition (11.5 projection condition and asymptotic score covariance), Exercise 11.1, Exercise 11.2, Exercise 11.3

**Regime.** Projection system (11.9) under (i) conditional homoskedasticity (11.8), (ii) common regressors X_j = X, or (iii) both.

**Delivers.** Simplified expressions (11.10), (11.11), and (11.12) for the cross-equation score covariance matrix Omega.

**Statement.**
Under conditional homoskedasticity (11.8) the matrix $\Omega$ simplifies to

$$
    \Omega=𝔼\left[\bar{X} _ {i}^{\prime} \Sigma \bar{X} _ {i}\right] \qquad (11.10)
$$

(see Exercise 11.1). When the regressors are common it simplies to

$$
    \Omega=𝔼\left[e e^{\prime} \otimes X X^{\prime}\right] \qquad (11.11)
$$

(see Exercise 11.2). Under both conditions (homoskedasticity and common regressors) it simplifies to

$$
    \Omega=\Sigma \otimes 𝔼\left[X X^{\prime}\right] \qquad (11.12)
$$

(see Exercise 11.3).

**Referenced equations:**

$$
    𝔼\left[e e^{\prime} \mid X\right]=\Sigma \qquad (11.8)
$$

**Proof.** Not proved in source. The book says: "(see Exercise 11.1)", "(see Exercise 11.2)", and "(see Exercise 11.3)".

**Note (addendum).** Mathematical completion (omitted proofs of (11.10)–(11.12)): Assume $(e _ {i}, X _ {1i}, \dots, X _ {mi})$ are identically distributed with $𝔼[\Vert\bar{X} _ {i}\Vert _ {F}^{2}\Vert e _ {i}\Vert^{2}] \lt \infty$ (guaranteed under fourth moments $\max _ {j}𝔼[e _ {ji}^{4}] \lt \infty$ and $\max _ {j}𝔼\Vert X _ {ji}\Vert^{4} \lt \infty$), and let $X _ {i}$ denote the union of $(X _ {1i}, \dots, X _ {mi})$ so $\bar{X} _ {i}$ is $\sigma(X _ {i})$-measurable. (1) *Proof of (11.10)*: Under (11.8) $𝔼[e _ {i}e _ {i}^{\prime} \mid X _ {i}] = \Sigma$ a.s. (finite second moments $𝔼\Vert\bar{X} _ {i}\Vert _ {F}^{2} \lt \infty$ and $𝔼\Vert e _ {i}\Vert^{2} \lt \infty$ already suffice here, because `Theorem 2.3` needs each entry of $\bar{X} _ {i}^{\prime}e _ {i}e _ {i}^{\prime}\bar{X} _ {i}$ to be integrable and (11.8) gives this: for each entry $x$ of $\bar{X} _ {i}$ and each $r$, `Theorem 2.3` applied to the bounded factor $\min(x^{2}, N)$ gives $𝔼[\min(x^{2}, N)e _ {ri}^{2}] = \Sigma _ {rr}𝔼[\min(x^{2}, N)]$, so monotone convergence yields $𝔼[x^{2}e _ {ri}^{2}] = \Sigma _ {rr}𝔼[x^{2}] \lt \infty$, and $\vert x\tilde{x}e _ {ri}e _ {si}\vert \le \frac{1}{2}(x^{2}e _ {ri}^{2} + \tilde{x}^{2}e _ {si}^{2})$ for entries $x, \tilde{x}$), applying the conditioning theorem (`Theorem 2.3`) entrywise gives $\Omega = 𝔼[𝔼[\bar{X} _ {i}^{\prime}e _ {i}e _ {i}^{\prime}\bar{X} _ {i} \mid X _ {i}]] = 𝔼[\bar{X} _ {i}^{\prime}𝔼[e _ {i}e _ {i}^{\prime} \mid X _ {i}]\bar{X} _ {i}] = 𝔼[\bar{X} _ {i}^{\prime}\Sigma\bar{X} _ {i}]$ (note that conditioning on the *joint* regressor vector $X _ {i}$ in (11.8) is essential: marginal homoskedasticity $𝔼[e _ {ji}^{2} \mid X _ {ji}] = \sigma _ {j}^{2}$ alone does not fix cross-equation blocks $𝔼[e _ {ji}e _ {\ell i}X _ {ji}X _ {\ell i}^{\prime}]$). (2) *Proof of (11.11)*: When $X _ {ji} = X _ {i} \in ℝ^{k}$ for all $j = 1, \dots, m$, $\bar{X} _ {i} = 𝑰 _ {m} \otimes X _ {i}^{\prime}$; applying `Theorem A.7` parts 4 and 2 ($(𝑨 \otimes 𝑩)^{\prime} = 𝑨^{\prime} \otimes 𝑩^{\prime}$ and $(𝑨 \otimes 𝑩)(𝑪 \otimes 𝑫) = 𝑨𝑪 \otimes 𝑩𝑫$; Magnus and Neudecker (2019, eqs. (2.3) and (2.6))) yields $\bar{X} _ {i}^{\prime}e _ {i}e _ {i}^{\prime}\bar{X} _ {i} = (𝑰 _ {m} \otimes X _ {i})(e _ {i}e _ {i}^{\prime} \otimes 1)(𝑰 _ {m} \otimes X _ {i}^{\prime}) = (e _ {i}e _ {i}^{\prime}) \otimes (X _ {i}X _ {i}^{\prime})$, and taking expectations gives $\Omega = 𝔼[ee^{\prime} \otimes XX^{\prime}]$. (3) *Proof of (11.12)*: Under both $X _ {j i} = X _ {i}$ and (11.8), conditioning on $X _ {i}$ inside (11.11) via `Theorem 2.3` and pulling the constant matrix $\Sigma$ through the bilinear Kronecker product gives $\Omega = 𝔼[𝔼[ee^{\prime} \mid X] \otimes XX^{\prime}] = 𝔼[\Sigma \otimes XX^{\prime}] = \Sigma \otimes 𝔼[XX^{\prime}]$.

**Note.** The book defers the derivations of (11.10), (11.11), and (11.12) to Exercise 11.1, Exercise 11.2, and Exercise 11.3, which are marked UNVERIFIED (exercises posed without solutions). Section 11.5 Asymptotic Distribution. Source passage: Ch_11/Ch_11.md, lines 329-347; manuscript p. 311.

**Note (references).** (1) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch11/SystemsAndSUR.lean#L1021-L1134)

---

[Next part](part_02.md)
