[Econometrics: records](../README.md) / [`ch03`](../ch03.md) / part 4 of 4

### Definition (3.19 maximum leverage)

**Depends on:** Definition (3.19 leverage value)

**Statement.**
The leverage value $h _ {i i}$ measures how unusual the $i^{t h}$ observation $X _ {i}$ is relative to the other observations in the sample. A large $h _ {i i}$ occurs when $X _ {i}$ is quite different from the other sample values. A measure of overall unusualness is the maximum leverage value

$$
    \bar{h}=\max _ {1 \leq i \leq n} h _ {i i} . \qquad (3.41)
$$

**Note (addendum).** Mathematical completion: For any $n \times k$ design $𝑿$ with $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, averaging $h _ {ii} \le \bar{h}$ across $i = 1, \dots, n$ and applying parts 1 and 3 of `Theorem 3.6` yields the sharp universal bounds $\frac{k}{n} = \frac{1}{n}\sum _ {i=1}^{n} h _ {ii} \le \bar{h} \le 1$, with $\bar{h} = k/n$ if and only if $h _ {11} = \dots = h _ {nn} = k/n$.

**Note.** Section 3.19 Leverage Values. Source passage: Ch_03/Ch_03.md, lines 1049-1053; manuscript p. 82.

---

### Definition (3.19 balanced and unbalanced designs)

**Depends on:** Definition (3.19 leverage value), Definition (3.19 maximum leverage)

**Statement.**
It is common to say that a regression design is **balanced** when the leverage values are all roughly equal to one another. From Theorem 3.6.3 we deduce that complete balance occurs when $h _ {i i}=\bar{h}=k / n$. An example of complete balance is when the regressors are all orthogonal dummy variables, each of which have equal occurrance of 0's and 1's.

A regression design is **unbalanced** if some leverage values are highly unequal from the others. The most extreme case is $\bar{h}=1$. An example where this occurs is when there is a dummy regressor which takes the value 1 for only one observation in the sample.

**Note (addendum).** Mathematical completion: Clarifying the complete-balance dummy-variable example: because ${\lbrace0, 1\rbrace}$-dummy columns $D _ {1}, \dots, D _ {k} \in \lbrace0, 1\rbrace^{n}$ have nonnegative entries, mutual orthogonality $D _ {j}^{\prime}D _ {\ell} = \sum _ {i=1}^{n} D _ {ji}D _ {\ell i} = 0$ ($j \ne \ell$) requires their active sets $S _ {j} := \lbrace i : D _ {ji} = 1\rbrace$ to be pairwise disjoint, so $𝑿^{\prime}𝑿 = \mathop{\mathrm{diag}}\nolimits(\vert S _ {1}\vert, \dots, \vert S _ {k}\vert)$ and $h _ {ii} = \sum _ {j=1}^{k} D _ {ji}/\vert S _ {j}\vert$. Consequently, orthogonal ${\lbrace0, 1\rbrace}$-dummies achieve complete balance $h _ {11} = \dots = h _ {nn} = k/n$ **if and only if** $S _ {1}, \dots, S _ {k}$ partition $\lbrace1, \dots, n\rbrace$ into $k$ equal-sized groups of size $\vert S _ {j}\vert = n/k$ (which corresponds to "equal occurrence of 0's and 1's", $\vert S _ {j}\vert = n/2$, specifically when $k = 2$ with $D _ {2} = 𝟏 _ {n} - D _ {1}$; for $k = 1$ with $\vert S _ {1}\vert = n/2$ and no intercept, $h _ {ii} \in \lbrace0, 2/n\rbrace$ is not ${1}/n$, whereas for $k \ge 3$ mutually orthogonal two-level factors with equal counts of both levels, complete balance $h _ {i i} = k/n$ is achieved via $\lbrace-1, +1\rbrace$ Hadamard coding satisfying $𝑿^{\prime}𝑿 = n𝑰 _ {k}$). In the extreme unbalanced example where column $j$ of full-rank $𝑿$ is the singleton indicator $s _ {i _ {0}}$, $s _ {i _ {0}} \in \mathop{\mathrm{col}}\nolimits(𝑿)$ implies $𝑷s _ {i _ {0}} = s _ {i _ {0}}$ and $h _ {i _ {0},i _ {0}} = \bar{h} = 1$.

**Note.** Section 3.19 Leverage Values. Source passage: Ch_03/Ch_03.md, lines 1055-1057; manuscript p. 82.

---

### Definition (3.20 leave-one-out regression estimator)

**Depends on:** Definition 3.1, Definition (3.10 stacked regression model)

**Statement.**
There are a number of statistical procedures – residual analysis, jackknife variance estimation, cross-validation, two-step estimation, hold-out sample evaluation – which make use of estimators constructed on sub-samples. Of particular importance is the case where we exclude a single observation and then repeat this for all observations. This is called **leave-one-out** (LOO) regression.

Specifically, the leave-one-out estimator of the regression coefficient $\beta$ is the least squares estimator constructed using the full sample excluding a single observation $i$. This can be written as

$$
    \begin{aligned}
    \widehat{\beta} _ {(-i)} & =\left(\sum _ {j \neq i} X _ {j} X _ {j}^{\prime}\right)^{-1}\left(\sum _ {j \neq i} X _ {j} Y _ {j}\right) \cr
    & =\left(𝑿^{\prime} 𝑿-X _ {i} X _ {i}^{\prime}\right)^{-1}\left(𝑿^{\prime} 𝒀-X _ {i} Y _ {i}\right) \cr
    & =\left(𝑿 _ {(-i)}^{\prime} 𝑿 _ {(-i)}\right)^{-1} 𝑿 _ {(-i)}^{\prime} 𝒀 _ {(-i)} . \qquad (3.42)
    \end{aligned}
$$

Here, $𝑿 _ {(-i)}$ and $𝒀 _ {(-i)}$ are the data matrices omitting the $i^{t h}$ row. The notation $\widehat{\beta} _ {(-i)}$ or $\widehat{\beta} _ {-i}$ is commonly used to denote an estimator with the $i^{t h}$ observation omitted. There is a leave-one-out estimator for each observation, $i=1, \ldots, n$, so we have $n$ such estimators.

**Note (addendum).** Mathematical completion: Here $𝑿 _ {(-i)} \in ℝ^{(n-1) \times k}$ and $𝒀 _ {(-i)} \in ℝ^{n-1}$, so unique existence of $\widehat{\beta} _ {(-i)}$ in (3.42) requires $n - 1 \ge k$ (i.e., $n \gt k \ge 1$), $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $h _ {ii} \lt 1$, because $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {(-i)}) = k \iff \det(𝑿^{\prime}𝑿 - X _ {i}X _ {i}^{\prime}) = \det(𝑿^{\prime}𝑿)(1 - h _ {ii}) \gt 0 \iff (\mathop{\mathrm{rank}}\nolimits(𝑿) = k \text{ and } h _ {ii} \lt 1)$ (`Theorem 3.7`; Horn and Johnson (2012, Section 0.8.5)).

**Note.** Section 3.20 Leave-One-Out Regression. Source passage: Ch_03/Ch_03.md, lines 1087-1099; manuscript p. 83.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Definition (3.20 leave-one-out prediction and residual)

**Depends on:** Definition (3.20 leave-one-out regression estimator), Definition (3.8 fitted value and residual)

**Statement.**
The leave-one-out predicted value for $Y _ {i}$ is $\widetilde{Y} _ {i}=X _ {i}^{\prime} \widehat{\beta} _ {(-i)}$. This is the predicted value obtained by estimating $\beta$ on the sample without observation $i$ and then using the covariate vector $X _ {i}$ to predict $Y _ {i}$. Notice that $\widetilde{Y} _ {i}$ is an authentic prediction as $Y _ {i}$ is not used to construct $\widetilde{Y} _ {i}$. This is in contrast to the fitted values $\widehat{Y} _ {i}$ which are functions of $Y _ {i}$.

The **leave-one-out residual**, **prediction error**, or **prediction residual** is $\widetilde{e} _ {i}=Y _ {i}-\widetilde{Y} _ {i}$. The prediction errors may be used as estimators of the errors instead of the residuals. The prediction errors are better estimators than the residuals because the former are based on authentic predictions.

**Note (addendum).** Mathematical completion: Well-posedness of $\widetilde{Y} _ {i} = X _ {i}^{\prime}\widehat{\beta} _ {(-i)}$ and $\widetilde{e} _ {i} = Y _ {i} - \widetilde{Y} _ {i}$ for a given $i \in \lbrace1, \dots, n\rbrace$ requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $h _ {ii} \lt 1$ (or more generally $X _ {i} \in \mathop{\mathrm{row}}\nolimits(𝑿 _ {(-i)})$ so $X _ {i}^{\prime}\widehat{\beta} _ {(-i)}$ is invariant across deleted-sample normal-equation solutions). Statistically, under mutually independent observations $(Y _ {j}, X _ {j}) _ {j=1}^{n}$ with $𝔼[e _ {j} \mid X _ {j}] = 0$, $\widehat{\beta} _ {(-i)}$ is measurable with respect to $\lbrace(Y _ {j}, X _ {j}) : j \ne i\rbrace$ and hence conditionally independent of $e _ {i}$ given $𝑿$, yielding $𝔼[\widetilde{e} _ {i} \mid 𝑿] = 0$ and $𝔼[\widetilde{e} _ {i}^{2} \mid 𝑿] = \sigma _ {i}^{2} + X _ {i}^{\prime}\mathop{\mathrm{var}}\nolimits[\widehat{\beta} _ {(-i)} \mid 𝑿]X _ {i} \ge \sigma _ {i}^{2}$, whereas $\widehat{e} _ {i}$ depends on $Y _ {i}$ and shrinks $𝔼[\widehat{e} _ {i}^{2} \mid 𝑿]$ to $(1 - h _ {ii})\sigma^{2}$ under homoskedasticity (`Result (4.10 conditional moments of residuals)` and `Theorem 4.6`).

**Note.** Section 3.20 Leave-One-Out Regression. Source passage: Ch_03/Ch_03.md, lines 1101-1103; manuscript p. 83.

---

### Theorem 3.7

**Depends on:** Definition (3.20 leave-one-out regression estimator), Definition (3.20 leave-one-out prediction and residual), Definition (3.19 leverage value), Theorem 3.2, Definition (3.8 fitted value and residual)

**Regime.** Deterministic least squares with both the full-sample and deleted-sample regressor cross-products invertible.

**Delivers.** Exact coefficient deletion and prediction-error formulas in terms of full-sample estimates and leverage.

**Statement.**
**Theorem 3.7** The leave-one-out estimator and prediction error equal

$$
    \widehat{\beta} _ {(-i)}=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i} \qquad (3.43)
$$

and

$$
    \widetilde{e} _ {i}=\left(1-h _ {i i}\right)^{-1} \widehat{e} _ {i} \qquad (3.44)
$$

where $h _ {i i}$ are the leverage values as defined in (3.40).

**Referenced equations:**

$$
    h _ {i i}=X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} . \qquad (3.40)
$$

$$
    \begin{aligned}
    \widehat{\beta} _ {(-i)} & =\left(\sum _ {j \neq i} X _ {j} X _ {j}^{\prime}\right)^{-1}\left(\sum _ {j \neq i} X _ {j} Y _ {j}\right) \cr
    & =\left(𝑿^{\prime} 𝑿-X _ {i} X _ {i}^{\prime}\right)^{-1}\left(𝑿^{\prime} 𝒀-X _ {i} Y _ {i}\right) \cr
    & =\left(𝑿 _ {(-i)}^{\prime} 𝑿 _ {(-i)}\right)^{-1} 𝑿 _ {(-i)}^{\prime} 𝒀 _ {(-i)} . \qquad (3.42)
    \end{aligned}
$$

**Proof.**
We complete the section with a proof of Theorem 3.7. The leave-one-out estimator (3.42) can be written as

$$
    \widehat{\beta} _ {(-i)}=\left(𝑿^{\prime} 𝑿-X _ {i} X _ {i}^{\prime}\right)^{-1}\left(𝑿^{\prime} 𝒀-X _ {i} Y _ {i}\right) . \qquad (3.47)
$$

Multiply (3.47) by $\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝑿-X _ {i} X _ {i}^{\prime}\right)$. We obtain

$$
    \widehat{\beta} _ {(-i)}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} X _ {i}^{\prime} \widehat{\beta} _ {(-i)}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀-X _ {i} Y _ {i}\right)=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} Y _ {i} .
$$

Rewriting

$$
    \widehat{\beta} _ {(-i)}=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i}\left(Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {(-i)}\right)=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i}
$$

which is (3.43). Premultiplying this expression by $X _ {i}^{\prime}$ and using definition (3.40) we obtain

$$
    X _ {i}^{\prime} \widehat{\beta} _ {(-i)}=X _ {i}^{\prime} \widehat{\beta}-X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i}=X _ {i}^{\prime} \widehat{\beta}-h _ {i i} \widetilde{e} _ {i} .
$$

Using the definitions for $\widehat{e} _ {i}$ and $\widetilde{e} _ {i}$ we obtain $\widetilde{e} _ {i}=\widehat{e} _ {i}+h _ {i i} \widetilde{e} _ {i}$. Re-writing we obtain (3.44).

**Note (addendum).** Mathematical completion (delete-1 rank equivalence and step-by-step Sherman–Morrison derivation): Provenance: Sherman and Morrison (1950); `Result (A.6 Sherman-Morrison formula)` and Horn and Johnson (2012, Section 0.7.4). Assume $n \gt k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (so $𝑿^{\prime}𝑿 \gt 0$ and $\det(𝑿^{\prime}𝑿) \gt 0$; at $n = k$, $𝑿 _ {(-i)} \in ℝ^{(k-1) \times k}$ has rank $\le k - 1 \lt k$ and $h _ {i i} = 1$). (1) *Exact delete-1 rank equivalence*: Factoring $𝑿 _ {(-i)}^{\prime}𝑿 _ {(-i)} = 𝑿^{\prime}𝑿 - X _ {i}X _ {i}^{\prime} = (𝑿^{\prime}𝑿)(𝑰 _ {k} - (𝑿^{\prime}𝑿)^{-1}X _ {i}X _ {i}^{\prime})$ and applying items 3 and 7 of `Theorem A.1` (Sylvester's determinant identity $\det(𝑰 _ {k} + 𝒖𝒗^{\prime}) = 1 + 𝒗^{\prime}𝒖$; Horn and Johnson (2012, Section 0.8.5)) gives $\det(𝑿 _ {(-i)}^{\prime}𝑿 _ {(-i)}) = \det(𝑿^{\prime}𝑿)\det(𝑰 _ {k} - (𝑿^{\prime}𝑿)^{-1}X _ {i}X _ {i}^{\prime}) = \det(𝑿^{\prime}𝑿)(1 - X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i}) = \det(𝑿^{\prime}𝑿)(1 - h _ {ii})$. Since $\det(𝑿^{\prime}𝑿) \gt 0$ and $0 \le h _ {ii} \le 1$ (`Theorem 3.6`), item 9 of `Theorem A.1` yields $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {(-i)}) = k \iff \det(𝑿 _ {(-i)}^{\prime}𝑿 _ {(-i)}) \ne 0 \iff 1 - h _ {ii} \gt 0$ (dropping $1 - h _ {ii} \gt 0$ falsifies the theorem: if column ${1}$ of $𝑿$ is $s _ {i}$, then $h _ {i i} = 1$, $𝑿 _ {(-i)}$ has a zero first column so $\widehat{\beta} _ {(-i)}$ is non-unique, and $(1 - h _ {i i})^{-1}$ divides by zero). (2) *Explicit Sherman–Morrison derivation*: Under $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ and $1 - h _ {ii} \gt 0$, `Result (A.6 Sherman-Morrison formula)` (display (A.2) with $𝑨 = 𝑿^{\prime}𝑿$ and $𝒃 = X _ {i}$, so $1 - 𝒃^{\prime}𝑨^{-1}𝒃 = 1 - h _ {ii} \gt 0$) gives $(𝑿 _ {(-i)}^{\prime}𝑿 _ {(-i)})^{-1} = (𝑿^{\prime}𝑿 - X _ {i}X _ {i}^{\prime})^{-1} = (𝑿^{\prime}𝑿)^{-1} + (1 - h _ {ii})^{-1}(𝑿^{\prime}𝑿)^{-1}X _ {i}X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}$. Post-multiplying by $𝑿 _ {(-i)}^{\prime}𝒀 _ {(-i)} = 𝑿^{\prime}𝒀 - X _ {i}Y _ {i}$ and substituting $(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀 = \widehat{\beta}$ and $X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i} = h _ {ii}$ yields $\widehat{\beta} _ {(-i)}$ ${} = \widehat{\beta} - (𝑿^{\prime}𝑿)^{-1}X _ {i}Y _ {i} + (1 - h _ {ii})^{-1}(𝑿^{\prime}𝑿)^{-1}X _ {i}(X _ {i}^{\prime}\widehat{\beta} - h _ {ii}Y _ {i})$ ${} = \widehat{\beta} - (1 - h _ {ii})^{-1}(𝑿^{\prime}𝑿)^{-1}X _ {i}[(1 - h _ {ii})Y _ {i} - X _ {i}^{\prime}\widehat{\beta} + h _ {ii}Y _ {i}]$ ${} = \widehat{\beta} - (1 - h _ {ii})^{-1}(𝑿^{\prime}𝑿)^{-1}X _ {i}(Y _ {i} - X _ {i}^{\prime}\widehat{\beta})$ ${} = \widehat{\beta} - (1 - h _ {ii})^{-1}(𝑿^{\prime}𝑿)^{-1}X _ {i}\widehat{e} _ {i}$. Consequently, $\widetilde{e} _ {i} = Y _ {i} - X _ {i}^{\prime}\widehat{\beta} _ {(-i)} = (Y _ {i} - X _ {i}^{\prime}\widehat{\beta}) + (1 - h _ {ii})^{-1}(X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i})\widehat{e} _ {i} = \widehat{e} _ {i} + h _ {ii}(1 - h _ {ii})^{-1}\widehat{e} _ {i} = (1 - h _ {ii})^{-1}\widehat{e} _ {i}$, proving (3.44), and substituting $(1 - h _ {ii})^{-1}\widehat{e} _ {i} = \widetilde{e} _ {i}$ into the formula for $\widehat{\beta} _ {(-i)}$ proves (3.43). (In the printed proof's closing step, subtracting both sides of $X _ {i}^{\prime}\widehat{\beta} _ {(-i)} = X _ {i}^{\prime}\widehat{\beta} - h _ {ii}\widetilde{e} _ {i}$ from $Y _ {i}$ gives $\widetilde{e} _ {i} = \widehat{e} _ {i} + h _ {ii}\widetilde{e} _ {i}$, i.e., $(1 - h _ {ii})\widetilde{e} _ {i} = \widehat{e} _ {i}$, which divides by $1 - h _ {ii} \gt 0$.)

**Note.** The end of Section 3.20 rewrites the deleted-sample normal equations, premultiplies by the omitted regressor and solves for its prediction error. Section 3.20 Leave-One-Out Regression. Source passage: Ch_03/Ch_03.md, lines 1107-1119; proof lines 1148-1172; manuscript p. 83.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Sherman, Jack and Winifred J. Morrison (1950): “Adjustment of an inverse matrix corresponding to a change in one element of a given matrix,” *The Annals of Mathematical Statistics*, 21, 124-127. · [DOI 10.1214/aoms/1177729893](https://doi.org/10.1214/aoms/1177729893)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1450-L1489). Also: [`theorem_3_7_looCoef_eq_olsCoef_deleted`](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1491-L1509), [`theorem_3_7_posDef_deleted_iff`](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1511-L1561)

---

### Result (3.20 vector of prediction errors)

**Depends on:** Theorem 3.7, Definition (3.19 leverage value), Definition (3.8 fitted value and residual)

**Regime.** Deterministic leave-one-out regression for which the diagonal correction is invertible.

**Delivers.** Vector representation of all deleted-observation prediction errors as scaled full-sample residuals.

**Statement.**
Then (3.44) is equivalent to

$$
    \widetilde{𝒆}=𝑴^{\ast} \widehat{𝒆} . \qquad (3.45)
$$

**Referenced equations:**

$$
    \widetilde{e} _ {i}=\left(1-h _ {i i}\right)^{-1} \widehat{e} _ {i} \qquad (3.44)
$$

**Proof.**
To write (3.44) in vector notation, define

$$
    \begin{aligned}
    𝑴^{\ast} & =\left(𝑰 _ {n}-\mathop{\mathrm{diag}}\nolimits\left\lbrace h _ {11}, . ., h _ {n n}\right\rbrace\right)^{-1} \cr
    & =\mathop{\mathrm{diag}}\nolimits\left\lbrace\left(1-h _ {11}\right)^{-1}, . .,\left(1-h _ {n n}\right)^{-1}\right\rbrace .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Well-posedness of $𝑴^{\ast} = (𝑰 _ {n} - \mathop{\mathrm{diag}}\nolimits\lbrace h _ {11}, \dots, h _ {nn}\rbrace)^{-1}$ and (3.45) across all $n$ observations simultaneously requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$ (`Definition (3.19 maximum leverage)`), since $\det(𝑰 _ {n} - \mathop{\mathrm{diag}}\nolimits\lbrace h _ {11}, \dots, h _ {nn}\rbrace) = \prod _ {i=1}^{n}(1 - h _ {ii}) \gt 0 \iff h _ {ii} \lt 1$ for every $i = 1, \dots, n$ (equivalently $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {(-i)}) = k$ for every $i = 1, \dots, n$ by `Theorem 3.7`). Combining (3.45) with (3.24) gives $\widetilde{𝒆} = 𝑴^{\ast}𝑴𝒆$, which is invariant to $\beta$ in $𝒀 = 𝑿\beta + 𝒆$ (note $𝑴^{\ast}𝑴$ is never idempotent for $k \ge 1$, since $\mathop{\mathrm{tr}}\nolimits(𝑴^{\ast}𝑴) = \sum _ {i=1}^{n}(1 - h _ {ii})^{-1}(1 - h _ {ii}) = n \ne n - k = \mathop{\mathrm{rank}}\nolimits(𝑴^{\ast}𝑴)$, and, writing $m _ {i j}$ for the $(i, j)$ entry of $𝑴$, it is symmetric if and only if $m _ {i j}(h _ {i i} - h _ {j j}) = 0$ for all $i, j$, as under equal leverages or for group-dummy regressors with unequal group sizes).

**Note.** Section 3.20 defines the diagonal matrix of the scalar corrections in (3.44) immediately before the vector identity. The diagonal matrix in the argument has entries equal to the reciprocals of one minus each leverage. Section 3.20 Leave-One-Out Regression. Source passage: Ch_03/Ch_03.md, lines 1134-1138; proof lines 1125-1132; manuscript p. 84.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1563-L1570)

---

### Definition (3.20 sample mean squared prediction error)

**Depends on:** Definition (3.20 leave-one-out prediction and residual), Definition (3.19 leverage value), Definition (3.8 fitted value and residual)

**Statement.**
One use of the prediction errors is to estimate the out-of-sample mean squared error:

$$
    \widetilde{\sigma}^{2}=\frac{1}{n} \sum _ {i=1}^{n} \widetilde{e} _ {i}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-2} \widehat{e} _ {i}^{2} . \qquad (3.46)
$$

This is known as the **sample mean squared prediction error**. Its square root $\widetilde{\sigma}=\sqrt{\widetilde{\sigma}^{2}}$ is the **prediction standard error**.

**Note (addendum).** Mathematical completion: Well-posedness of $\widetilde{\sigma}^{2}$ and $\widetilde{\sigma} = \sqrt{\widetilde{\sigma}^{2}} \ge 0$ in (3.46) requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$. Note the notation reuse within Chapter 3: $\widetilde{\sigma}^{2}$ in (3.46) is the feasible leave-one-out cross-validation mean squared prediction error $n^{-1}\sum _ {i=1}^{n}(1 - h _ {ii})^{-2}\widehat{e} _ {i}^{2}$ (used in `Theorem 4.6` and `Definition (4.18 leave-one-out cross validation)`), not the infeasible true-error second moment $n^{-1}\sum _ {i=1}^{n} e _ {i}^{2}$ denoted $\widetilde{\sigma}^{2}$ in (3.25).

**Note.** The symbol used here for the prediction-error statistic also denotes a different, infeasible variance estimator in Section 3.13. Section 3.20 Leave-One-Out Regression. Source passage: Ch_03/Ch_03.md, lines 1140-1146; manuscript p. 84.

---

### Definition (3.21 influential observation)

**Depends on:** Definition (3.20 leave-one-out regression estimator)

**Statement.**
Another use of the leave-one-out estimator is to investigate the impact of **influential observations**, sometimes called **outliers**. We say that observation $i$ is influential if its omission from the sample induces a substantial change in a parameter estimate of interest.

**Note.** Section 3.21 Influential Observations. Source passage: Ch_03/Ch_03.md, lines 1176-1176; manuscript p. 84.

---

### Result (3.21 case deletion and fitted values)

**Depends on:** Theorem 3.7, Definition (3.19 leverage value), Definition (3.20 leave-one-out prediction and residual)

**Regime.** Deterministic full-sample and leave-one-out regressions for which the displayed inverses exist.

**Delivers.** The individual change in the fitted outcome equals leverage times the leave-one-out prediction error.

**Statement.**
Observation $i$ is influential for the predicted value if $\left\vert h _ {i i} \widetilde{e} _ {i}\right\vert$ is large, which requires that both $h _ {i i}$ and $\left\vert\widetilde{e} _ {i}\right\vert$ are large.

**Referenced equations:**

$$
    \widehat{\beta} _ {(-i)}=\widehat{\beta}-\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i} \qquad (3.43)
$$

**Proof.**
From (3.43) we know that

$$
    \widehat{\beta}-\widehat{\beta} _ {(-i)}=\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i} . \qquad (3.48)
$$

By direct calculation of this quantity for each observation $i$, we can directly discover if a specific observation $i$ is influential for a coefficient estimate of interest.

For a general assessment, we can focus on the predicted values. The difference between the full-sample and leave-one-out predicted values is

$$
    \widehat{Y} _ {i}-\widetilde{Y} _ {i}=X _ {i}^{\prime} \widehat{\beta}-X _ {i}^{\prime} \widehat{\beta} _ {(-i)}=X _ {i}^{\prime}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i}=h _ {i i} \widetilde{e} _ {i}
$$

which is a simple function of the leverage values $h _ {i i}$ and prediction errors $\widetilde{e} _ {i}$.

**Note (addendum).** Mathematical completion: Assume $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $h _ {ii} \lt 1$. Substituting (3.44) into (3.48) and the fitted-value shift expresses both diagnostics purely in terms of full-sample quantities: $\widehat{\beta} - \widehat{\beta} _ {(-i)} = (1 - h _ {ii})^{-1}(𝑿^{\prime}𝑿)^{-1}X _ {i}\widehat{e} _ {i}$ and $\widehat{Y} _ {i} - \widetilde{Y} _ {i} = \widetilde{e} _ {i} - \widehat{e} _ {i} = h _ {ii}\widetilde{e} _ {i} = \frac{h _ {ii}}{1 - h _ {ii}}\widehat{e} _ {i}$. Across the entire sample vector, deleting observation $i$ shifts the fitted vector by $\widehat{𝒀} - 𝑿\widehat{\beta} _ {(-i)} = 𝑿(\widehat{\beta} - \widehat{\beta} _ {(-i)}) = (𝑷s _ {i})\widetilde{e} _ {i}$, whose squared Euclidean norm is $\Vert\widehat{𝒀} - 𝑿\widehat{\beta} _ {(-i)}\Vert _ {2}^{2} = s _ {i}^{\prime}𝑷^{2}s _ {i}\widetilde{e} _ {i}^{2} = h _ {ii}\widetilde{e} _ {i}^{2} = \frac{h _ {ii}}{(1 - h _ {ii})^{2}}\widehat{e} _ {i}^{2}$ (proportional to Cook's distance). Note also that because $h _ {ii} \in [0, 1)$ is bounded whereas $\vert\widetilde{e} _ {i}\vert \in [0, \infty)$ is unbounded, $\vert h _ {ii}\widetilde{e} _ {i}\vert$ vanishes whenever $h _ {i i} = 0$ or $\widetilde{e} _ {i} = 0$, and is large whenever $h _ {ii} \gt 0$ and $\vert\widetilde{e} _ {i}\vert \gg 1/h _ {ii}$.

**Note.** Section 3.21 subtracts the deleted coefficient and premultiplies by the observation's regressor. Section 3.21 Influential Observations. Source passage: Ch_03/Ch_03.md, lines 1198-1198; proof lines 1180-1184, 1186-1186, 1191-1197; manuscript p. 85.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1572-L1589)

---

### Definition (3.21 leverage point)

**Depends on:** Definition (3.19 leverage value), Definition (3.21 influential observation), Definition (3.20 leave-one-out prediction and residual)

**Statement.**
One way to think about this is that a large leverage value $h _ {i i}$ gives the potential for observation $i$ to be influential. A large $h _ {i i}$ means that observation $i$ is unusual in the sense that the regressor $X _ {i}$ is far from its sample mean. We call an observation with large $h _ {i i}$ a **leverage point**. A leverage point is not necessarily influential as the latter also requires that the prediction error $\widetilde{e} _ {i}$ is large.

**Note (addendum).** Mathematical completion: When $𝑿 = [𝟏 _ {n}\mkern5mu 𝑿 _ {2}]$ includes an intercept and has $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, the decomposition $h _ {ii} = \frac{1}{n} + \frac{1}{n}(X _ {2i} - \bar{X} _ {2})^{\prime}\widehat{\boldsymbol{\Sigma}} _ {2}^{-1}(X _ {2i} - \bar{X} _ {2})$ with $\widehat{\boldsymbol{\Sigma}} _ {2} := n^{-1}\sum _ {j=1}^{n}(X _ {2j} - \bar{X} _ {2})(X _ {2j} - \bar{X} _ {2})^{\prime} \gt 0$ (`Theorem 3.6`) makes precise how $h _ {i i}$ measures squared sample Mahalanobis distance of $X _ {2i}$ from $\bar{X} _ {2}$ (whereas in a regression without an intercept, $h _ {ii} = X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i}$ measures ellipsoidal distance of $X _ {i}$ from the origin $𝟎 _ {k}$ rather than from $\bar{X}$).

**Note.** Section 3.21 Influential Observations. Source passage: Ch_03/Ch_03.md, lines 1200-1200; manuscript p. 85.

---

### Definition (3.21 DFBETA)

**Depends on:** Definition (3.21 influential observation)

**Statement.**
To determine if any individual observations are influential in this sense several diagnostics have been proposed (some names include DFITS, Cook's Distance, and Welsch Distance). Unfortunately, from a statistical perspective it is difficult to recommend these diagnostics for applications as they are not based on statistical theory. Probably the most relevant measure is the change in the coefficient estimates given in (3.48).
The ratio of these changes to the coefficient's standard error is called its DFBETA, and is a postestimation diagnostic available in Stata. While there is no magic threshold, the concern is whether or not an individual observation meaningfully changes an estimated coefficient of interest.

**Referenced equations:**

$$
    \widehat{\beta}-\widehat{\beta} _ {(-i)}=\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widetilde{e} _ {i} . \qquad (3.48)
$$

**Note (addendum).** Mathematical completion: Formally, for observation $i \in \lbrace1, \dots, n\rbrace$ and regressor $j \in \lbrace1, \dots, k\rbrace$ under $n \gt k + 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $h _ {ii} \lt 1$, Belsley, Kuh and Welsch (1980, p. 13) and Stata's `dfbeta` define $\mathrm{DFBETA} _ {ij} := \frac{\widehat{\beta} _ {j} - \widehat{\beta} _ {(-i),j}}{s _ {(-i)}\sqrt{[(𝑿^{\prime}𝑿)^{-1}] _ {jj}}} = \frac{[(𝑿^{\prime}𝑿)^{-1}X _ {i}] _ {j}\widehat{e} _ {i}}{(1 - h _ {ii})s _ {(-i)}\sqrt{[(𝑿^{\prime}𝑿)^{-1}] _ {jj}}}$, where $s _ {(-i)}^{2} := \frac{1}{n - k - 1}\sum _ {m \ne i}(Y _ {m} - X _ {m}^{\prime}\widehat{\beta} _ {(-i)})^{2} \gt 0$ is the leave-one-out bias-corrected error variance estimator (some texts replace $s _ {(-i)}$ with the full-sample $s \gt 0$; well-posedness requires positive residual variance on the deleted sample).

**Note.** Section 3.21 Influential Observations. Source passage: Ch_03/Ch_03.md, lines 1202-1203; manuscript p. 85.

**Note (references).** (1) Belsley, David A., Edwin Kuh, and Roy E. Welsch (1980): *Regression Diagnostics: Identifying Influential Data and Sources of Collinearity*, Wiley. · [DOI 10.1002/0471725153](https://doi.org/10.1002/0471725153) · [ISBN 0-471-05856-4](https://openlibrary.org/books/OL4415962M)

---

### Definition (3.21 maximum prediction change)

**Depends on:** Definition (3.21 influential observation), Definition (3.19 leverage value), Definition (3.20 leave-one-out prediction and residual)

**Statement.**
A simple diagnostic for influential observations is to calculate

$$
    \text { Influence }=\max _ {1 \leq i \leq n}\left\vert\widehat{Y} _ {i}-\widetilde{Y} _ {i}\right\vert=\max _ {1 \leq i \leq n}\left\vert h _ {i i} \widetilde{e} _ {i}\right\vert .
$$

This is the largest (absolute) change in the predicted value due to a single observation. If this diagnostic is large relative to the distribution of $Y$ it may indicate that that observation is influential.

**Note (addendum).** Mathematical completion: Well-posedness of $\text{Influence} = \max _ {1 \le i \le n}\vert\widehat{Y} _ {i} - \widetilde{Y} _ {i}\vert = \max _ {1 \le i \le n}\frac{h _ {ii}}{1 - h _ {ii}}\vert\widehat{e} _ {i}\vert$ requires $n \gt k \ge 1$, $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, and $\bar{h} = \max _ {1 \le i \le n} h _ {ii} \lt 1$ (if $h _ {i i} = 1$, $\widehat{e} _ {i} = 0$ by `Theorem 3.6`, leaving $\widetilde{Y} _ {i}$ and $\widetilde{e} _ {i}$ undefined because $𝑿 _ {(-i)}$ is rank-deficient).

**Note.** Section 3.21 Influential Observations. Source passage: Ch_03/Ch_03.md, lines 1204-1210; manuscript p. 85-86.

---

### Definition (3.22 CPS estimation sample)

**Depends on:** Definition (3.2 dataset and sample)

**Statement.**
In this section we describe the data set used in the empirical illustrations.

The Current Population Survey (CPS) is a monthly survey of about 57,000 U.S. households conducted by the Bureau of the Census of the Bureau of Labor Statistics. The CPS is the primary source of information on the labor force characteristics of the U.S. population. The survey covers employment, earnings, educational attainment, income, poverty, health insurance coverage, job experience, voting and registration, computer usage, veteran status, and other variables. Details can be found at `www.census.gov/program-surveys/cps.html`.

From the March 2009 survey we extracted the individuals with non-allocated variables who were full-time employed (defined as those who had worked at least 36 hours per week for at least 48 weeks the past year), and excluded those in the military. This sample has 50,742 individuals. We extracted 14 variables from the CPS on these individuals and created the data set `cps09mar`. This data set, and all others used in this textbook, are available at `http://www.ssc.wisc.edu/~bhansen/econometrics/`.

**Note.** Section 3.22 CPS Data Set. Source passage: Ch_03/Ch_03.md, lines 1226-1230; manuscript p. 87.

---

### Procedure (3.23 numerical least squares computation)

**Depends on:** Theorem 3.2

**Statement.**
To obtain the least squares estimate $\widehat{\beta}=\left(𝑿^{\prime} 𝑿\right)^{-1}\left(𝑿^{\prime} 𝒀\right)$ we need to either invert $𝑿^{\prime} 𝑿$ or solve a system of equations. To be specific, let $𝑨=𝑿^{\prime} 𝑿$ and $𝒄=𝑿^{\prime} 𝒀$ so that the least squares estimate can be written as either the solution to

$$
    𝑨 \widehat{\beta}=𝒄 \qquad (3.50)
$$

or as

$$
    \widehat{\beta}=𝑨^{-1} 𝒄 . \qquad (3.51)
$$

The equations (3.50) and (3.51) are algebraically identical but they suggest two distinct numerical approaches to obtain $\widehat{\beta}$. (3.50) suggests solving a system of $k$ equations. (3.51) suggests finding $𝑨^{-1}$ and then multiplying by $𝒄$. While the two expressions are algebraically identical the implied numerical approaches are different.

In a nutshell, solving the system of equations (3.50) is numerically preferred to the matrix inversion problem (3.51). Directly solving (3.50) is faster and produces a solution with a higher degree of numerical accuracy. Thus (3.50) is generally recommended over (3.51). However, in most practical applications the choice will not make any practical difference. Contexts where the choice may make a difference is when the matrix $𝑨$ is ill-conditioned (to be discussed in Section 3.24) or of extremely high dimension.

Numerical methods to solve the system of equations (3.50) and calculate $𝑨^{-1}$ are discussed in Sections A.18 and A.19, respectively.

Statistical packages use a variety of matrix methods to solve (3.50). Stata uses the sweep algorithm which is a variant of the Gauss-Jordan algorithm discussed in Section A.18. (For the sweep algorithm see Goodnight (1979).) In R, `solve(A,b)` uses the QR decomposition. In MATLAB, `A\b` uses the Cholesky decomposition when $𝑨$ is positive definite and the QR decomposition otherwise.

**Note (addendum).** Mathematical completion: Assume $n \ge k \ge 1$ and $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$, so $𝑨 = 𝑿^{\prime}𝑿 \gt 0$. (1) *Arithmetic complexity*: After forming $𝑨 = 𝑿^{\prime}𝑿$ ($n k^{2}$ flops), solving $𝑨\widehat{\beta} = 𝒄$ via Cholesky factorization $𝑨 = 𝑳𝑳^{\prime}$ (`Procedure (A.18 Cholesky solution method for positive definite linear systems)`) takes $\frac{1}{3}k^{3} + O(k^{2})$ flops, whereas forming $𝑨^{-1}$ explicitly (`Procedure (A.19 algorithmic matrix inversion)`) takes $k^{3} + O(k^{2})$ flops (three times the cubic solve cost) and has larger forward/backward rounding error bounds. (2) *Normal equations vs direct thin QR on* $𝑿$: Note that R's `solve(A, b)` uses LU factorization with partial pivoting on $𝑨$ (whereas R's `lm` and `qr.solve(X, Y)` apply Householder QR directly to $𝑿$). Forming the cross-product $𝑨 = 𝑿^{\prime}𝑿$ **squares** the spectral condition number, $\kappa _ {2}(𝑿^{\prime}𝑿) = (\sigma _ {1}(𝑿)/\sigma _ {k}(𝑿))^{2} = \kappa _ {2}(𝑿)^{2}$ (`Definition (A.12 singular values)`; Horn and Johnson (2012, Section 5.8)), whereas thin Householder QR $𝑿 = 𝑸𝑹$ ($𝑸^{\prime}𝑸 = 𝑰 _ {k}$, solving $𝑹\widehat{\beta} = 𝑸^{\prime}𝒀$; `Result (A.17 existence of the QR decomposition)`) avoids squaring $\kappa _ {2}(𝑿)$ and remains accurate when $10^{8} \lesssim \kappa _ {2}(𝑿) \ll 10^{16}$ in IEEE-754 double precision.

**Note.** The manuscript compares solving the normal equations directly with computing the inverse and multiplying. Section 3.23 Numerical Computation. Source passage: Ch_03/Ch_03.md, lines 1240-1258; manuscript p. 87-88.

**Note (references).** (1) Goodnight, James H. (1979): “A tutorial on the SWEEP operator,” *The American Statistician*, 33, 149-158. · [DOI 10.1080/00031305.1979.10482685](https://doi.org/10.1080/00031305.1979.10482685) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Result (3.24 collinearity and nonuniqueness)

**Depends on:** Theorem 3.1, Definition (3.10 stacked regression model)

**Regime.** Deterministic design with linearly dependent regressor columns.

**Delivers.** Singularity of the regressor cross-product and nonuniqueness of the least squares coefficient.

**Statement.**
For the least squares estimator to be uniquely defined the regressors cannot be linearly dependent. However, it is quite easy to *attempt* to calculate a regression with linearly dependent regressors. This can occur for many reasons, including the following.

1. Including the same regressor twice.
2. Including regressors which are a linear combination of one another, such as *education*, *experience* and *age* in the CPS data set example (recall, *experience* is defined as *age*-*education*-6).
3. Including a dummy variable and its square.
4. Estimating a regression on a sub-sample for which a dummy variable is either all zeros or all ones.
5. Including a dummy variable interaction which yields all zeros.
6. Including more regressors than observations.

In any of the above cases the regressors are linearly dependent so $𝑿^{\prime} 𝑿$ is singular and the least squares estimator is not unique.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of all six collinearity cases, singularity of $𝑿^{\prime}𝑿$, and Moore–Penrose solution set): Let $𝑿 = [𝒙 _ {1} \cdots 𝒙 _ {k}] \in ℝ^{n \times k}$ ($n, k \ge 1$). (1) *Verification of linear dependence (*$\exists c \in ℝ^{k} \setminus \lbrace 𝟎 _ {k}\rbrace,\thinspace 𝑿c = 𝟎 _ {n}$*) in items 1–6*: In item 1, $𝒙 _ {j} = 𝒙 _ {\ell}$ ($j \ne \ell$) gives $𝑿(e _ {j} - e _ {\ell}) = 𝟎 _ {n}$; in item 2, $\textit{experience} _ {i} = \textit{age} _ {i} - \textit{education} _ {i} - 6$ gives $𝑿c = 𝟎 _ {n}$ **when an intercept column $𝟏 _ {n}$ is also included** (without $𝟏 _ {n}$ in $\mathop{\mathrm{col}}\nolimits(𝑿)$, the constant shift $-6$ prevents exact linear dependence unless the other three columns already span $𝟏 _ {n}$); in item 3, $D _ {i} \in \lbrace0, 1\rbrace \implies D _ {i}^{2} = D _ {i}$, reducing to item 1; in item 4, $D = 𝟎 _ {n}$ gives $𝑿e _ {j} = 𝟎 _ {n}$ directly, while $D = 𝟏 _ {n}$ gives linear dependence **provided an intercept (or $𝟏 _ {n}$ in the span of the other regressors) is present** so $D - 𝟏 _ {n} = 𝟎 _ {n}$; in item 5, a zero interaction column gives $𝑿e _ {j} = 𝟎 _ {n}$; in item 6 ($k \gt n$), $\mathop{\mathrm{rank}}\nolimits(𝑿) \le \min(n, k) = n \lt k$, so rank-nullity $\dim\ker(𝑿) = k - \mathop{\mathrm{rank}}\nolimits(𝑿) \ge k - n \ge 1$ guarantees $c \ne 𝟎 _ {k}$ with $𝑿c = 𝟎 _ {n}$ (Horn and Johnson (2012, Section 0.4.4)). (2) *Singularity and non-uniqueness*: Whenever $𝑿c = 𝟎 _ {n}$ with $c \ne 𝟎 _ {k}$, $(𝑿^{\prime}𝑿)c = 𝑿^{\prime}(𝑿c) = 𝟎 _ {k}$, so $𝑿^{\prime}𝑿$ is singular (`Definition (A.6 matrix rank nonsingularity and inverse)`). Moreover, by `Definition (A.6 Moore-Penrose generalized inverse)` and Magnus and Neudecker (2019, Theorem 11.34), $\mathop{\mathrm{SSE}}\nolimits(\beta) = \Vert(𝑰 _ {n} - 𝑿𝑿^{-})𝒀\Vert _ {2}^{2} + \Vert 𝑿(\beta - 𝑿^{-}𝒀)\Vert _ {2}^{2}$ always attains its global minimum on the infinite affine subspace $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in ℝ^{k}} \mathop{\mathrm{SSE}}\nolimits(\beta) = \lbrace 𝑿^{-}𝒀 + (𝑰 _ {k} - 𝑿^{-}𝑿)q : q \in ℝ^{k}\rbrace$ (in particular, $\widehat{\beta} + tc$ minimizes $\mathop{\mathrm{SSE}}\nolimits$ for every $t \in ℝ$), while every minimizer produces the same unique fitted vector $\widehat{𝒀} = 𝑿𝑿^{-}𝒀$.

**Note.** Section 3.24 Collinearity Errors. Source passage: Ch_03/Ch_03.md, lines 1262-1271; manuscript p. 88.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1593-L1654). Also: [`result_3_24_collinearity_nonuniqueness_exists`](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L1656-L1667)

---

### Definition (3.24 reciprocal condition number)

**Depends on:** Definition (3.10 stacked regression model)

**Statement.**
How can we numerically check if a matrix $𝑨$ is singular? A standard diagnostic is the **reciprocal condition number**

$$
    C=\frac{\lambda _ {\min }(𝑨)}{\lambda _ {\max }(𝑨)} .
$$

If $C=0$ then $𝑨$ is singular. If $C=1$ then $𝑨$ is perfectly balanced. If $C$ is extremely small we say that $𝑨$ is **ill-conditioned**. The reciprocal condition number can be calculated in MATLAB or R by the `rcond` command. Unfortunately, there is no accepted tolerance for how small $C$ should be before regarding $𝑨$ as numerically singular, in part since `rcond(A)` can return a positive (but small) result even if $𝑨$ is algebraically singular. However, in double precision (which is typically used for computation) numerical accuracy is bounded by $2^{-52} \simeq \text{2e-16}$, suggesting the minimum bound $C \geq \text{2e-16}$.

Checking for numerical singularity is complicated by the fact that low values of $C$ can also be caused by unbalanced or highly correlated regressors.

**Note (addendum).** Mathematical completion: For $𝑨 = 𝑿^{\prime}𝑿 \in ℝ^{k \times k}$ ($𝑨 \ge 0$, so all eigenvalues are real and nonnegative by item 4 of `Theorem A.4`), $C = \lambda _ {\min}(𝑨)/\lambda _ {\max}(𝑨) \in [0, 1]$ is well-defined whenever $𝑿 \ne 𝟎 _ {n \times k}$ (which ensures $\lambda _ {\max}(𝑨) \gt 0$; at $𝑿 = 𝟎$, ${0}/0$ is undefined), with $C = 0 \iff \lambda _ {\min}(𝑨) = 0 \iff \det 𝑨 = 0$ (`Theorem A.2` item 3) and $C = 1 \iff \lambda _ {\min}(𝑨) = \lambda _ {\max}(𝑨) = c \gt 0 \iff 𝑨 = c𝑰 _ {k}$ (`Theorem A.3`). When $𝑨 \gt 0$, $C = \kappa _ {2}(𝑨)^{-1}$ is the reciprocal of the spectral condition number $\kappa _ {2}(𝑨) := \Vert 𝑨\Vert _ {2}\Vert 𝑨^{-1}\Vert _ {2} = \lambda _ {\max}(𝑨)/\lambda _ {\min}(𝑨) \ge 1$ (`Definition (A.23 spectral norm)`, Horn and Johnson (2012, Section 5.8)), which bounds relative solution perturbations in $𝑨\widehat{\beta} = 𝒄$. Note that MATLAB's and R's `rcond(A)` actually estimate the $\ell _ {1}$-norm reciprocal condition number $(\Vert 𝑨\Vert _ {1}\Vert 𝑨^{-1}\Vert _ {1})^{-1}$ rather than the eigenvalue ratio $\lambda _ {\min}(𝑨)/\lambda _ {\max}(𝑨)$, though on $ℝ^{k \times k}$ the two agree within $k^{-1} \le \kappa _ {1}(𝑨)/\kappa _ {2}(𝑨) \le k$ (Horn and Johnson (2012, Problem 5.6.P23)).

**Note.** Section 3.24 Collinearity Errors. Source passage: Ch_03/Ch_03.md, lines 1278-1286; manuscript p. 89.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

### Procedure (3.24 regressor orthogonalization)

**Depends on:** Definition (3.8 fitted value and residual), Definition (3.24 reciprocal condition number)

**Statement.**
Ill-conditioning can often be completely eliminated by orthogonalization of the regressors. This is achieved by sequentially regressing each variable (each column in $𝑿$ ) on the preceeding variables (each preceeding column), taking the residual, and then rescaling to have a unit variance. This will produce regressors which algebraically satisfy $𝑿^{\prime} 𝑿=n 𝑰 _ {n}$ and have a condition number of $C=1$.

**Note (printed slip).** The passage prints X′X = n Iₙ for the orthogonalized regressors. X has k columns, so X′X is k × k; read X′X = n Iₖ.

**Note (addendum).** Mathematical completion: Let $𝑿 = [𝒙 _ {1} \cdots 𝒙 _ {k}] \in ℝ^{n \times k}$ ($n \ge k \ge 1$). Explicitly, sequential Gram–Schmidt residualization sets $𝒖 _ {1} := 𝒙 _ {1}$, $𝒛 _ {1} := \sqrt{n}\thinspace 𝒖 _ {1}/\Vert 𝒖 _ {1}\Vert _ {2}$, and for $j = 2, \dots, k$, $𝒖 _ {j} := 𝒙 _ {j} - \sum _ {\ell=1}^{j-1}(n^{-1}𝒛 _ {\ell}^{\prime}𝒙 _ {j})𝒛 _ {\ell}$ (the OLS residual of $𝒙 _ {j}$ on $[𝒙 _ {1} \cdots 𝒙 _ {j-1}]$) and $𝒛 _ {j} := \sqrt{n}\thinspace 𝒖 _ {j}/\Vert 𝒖 _ {j}\Vert _ {2}$, producing $𝒁 = [𝒛 _ {1} \cdots 𝒛 _ {k}]$ with $𝒁^{\prime}𝒁 = n𝑰 _ {k}$ (see printed-slip note) and $C(𝒁^{\prime}𝒁) = n/n = 1$. Two Lean-4 preconditions are essential: (1) every divisor $\Vert 𝒖 _ {j}\Vert _ {2}$ is nonzero **if and only if** $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (Horn and Johnson (2012, Section 0.6.4)); (2) "rescaling to have a unit variance" must be read as rescaling to unit **uncentered sample mean square** $n^{-1}\Vert 𝒖 _ {j}\Vert _ {2}^{2} = 1$, because if $𝒙 _ {1} = 𝟏 _ {n}$ is an intercept its centered sample variance is ${0}$ while $n^{-1}\Vert 𝟏 _ {n}\Vert _ {2}^{2} = 1$ (and for $j \ge 2$ when $𝒙 _ {1} = 𝟏 _ {n}$, $𝟏 _ {n}^{\prime}𝒖 _ {j} = 0$ implies $\bar{u} _ {j} = 0$ so $n^{-1}\sum _ {i=1}^{n}(u _ {ji} - \bar{u} _ {j})^{2} = n^{-1}\Vert 𝒖 _ {j}\Vert _ {2}^{2}$, whereas using degrees-of-freedom divisor $n - 1$ would give $𝒛 _ {j}^{\prime}𝒛 _ {j} = n - 1 \ne n$). In floating-point arithmetic, classical one-pass Gram–Schmidt can lose orthogonality on severely ill-conditioned $𝑿$ unless computed via modified Gram–Schmidt or Householder QR (`Result (A.17 existence of the QR decomposition)`).

**Note.** The application to powers of work experience continues in the Section 3.24 example. Section 3.24 Collinearity Errors. Source passage: Ch_03/Ch_03.md, lines 1294-1294; manuscript p. 89.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

---

[Previous part](part_03.md) · End of [`ch03`](../ch03.md)
