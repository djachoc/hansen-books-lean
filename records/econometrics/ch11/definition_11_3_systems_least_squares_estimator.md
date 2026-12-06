[Econometrics: records](../README.md) / [`ch11`](README.md)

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
