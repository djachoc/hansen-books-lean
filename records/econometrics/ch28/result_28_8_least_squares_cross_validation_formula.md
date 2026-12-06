[Econometrics: records](../README.md) / [`ch28`](README.md)

### Result (28.8 least squares cross-validation formula)

**Depends on:** Definition (28.8 leave-one-out cross-validation criterion), Theorem 3.7

**Regime.** Deterministic algebraic identity for linear least squares estimation with well-defined leverage values $h _ {ii}\lt1$; inherited: Theorem 3.7.

**Delivers.** Closed-form representation $\mathrm{CV}=n^{-1}\sum _ {i=1}^n(1-h _ {ii})^{-2}\widehat{e} _ i^2$ computed from a single full-sample least squares fit.

**Statement.**

$$
    \mathrm{CV}=\frac{1}{n} \sum _ {i=1}^{n} \widetilde{e} _ {i}^{2}=\frac{1}{n} \sum _ {i=1}^{n}\left(1-h _ {i i}\right)^{-2} \widehat{e} _ {i}^{2} .
$$

**Referenced equations:**

$$
    \begin{aligned}
    \widehat{\beta} _ {(-i)} & =\left(\sum _ {j \neq i} X _ {j} X _ {j}^{\prime}\right)^{-1}\left(\sum _ {j \neq i} X _ {j} Y _ {j}\right) \cr
    & =\left(𝑿^{\prime} 𝑿-X _ {i} X _ {i}^{\prime}\right)^{-1}\left(𝑿^{\prime} 𝒀-X _ {i} Y _ {i}\right) \cr
    & =\left(𝑿 _ {(-i)}^{\prime} 𝑿 _ {(-i)}\right)^{-1} 𝑿 _ {(-i)}^{\prime} 𝒀 _ {(-i)} . \qquad (3.42)
    \end{aligned}
$$

**Proof.**
In least squares estimation the CV criterion has a simple computational implementation. Theorem 3.7 shows that the leave-one-out least squares estimator (3.42) equals

$$
    \widehat{\beta} _ {(-i)}=\widehat{\beta}-\frac{1}{\left(1-h _ {i i}\right)}\left(𝑿^{\prime} 𝑿\right)^{-1} X _ {i} \widehat{e} _ {i}
$$

where $\widehat{e} _ {i}$ are the least squares residuals and $h _ {i i}$ are the leverage values. The prediction error thus equals

$$
    \widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widehat{\beta} _ {(-i)}=\left(1-h _ {i i}\right)^{-1} \widehat{e} _ {i}
$$

where the second equality is from Theorem 3.7. Consequently the CV criterion is

**Note (addendum).** Mathematical completion: Assume $\mathop{\mathrm{rank}}\nolimits(𝑿) = k \le n$ so $𝑿^{\prime}𝑿 \gt 0$ is invertible. First, by the rank-one determinant identity $\det(𝑿^{\prime}𝑿 - X _ {i}X _ {i}^{\prime}) = \det(𝑿^{\prime}𝑿)(1 - h _ {ii})$ where $0 \le h _ {ii} = X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}X _ {i} \le 1$ (`Theorem 3.6`), the deleted design matrix $𝑿 _ {(-i)}$ has full column rank $k$ if and only if $h _ {ii} \lt 1$ (counterexample at $h _ {i i} = 1$: a dummy regressor equal to ${1}$ solely at observation $i$ makes $𝑿 _ {(-i)}^{\prime}𝑿 _ {(-i)}$ singular and $\widehat{e} _ {i} = 0$, leaving $(1 - h _ {ii})^{-1}\widehat{e} _ {i} = 0/0$ undefined). When $h _ {ii} \lt 1$ for all $i = 1, \dots, n$, the Sherman–Morrison rank-one inverse formula (Horn and Johnson (2012, Section 0.7.4); `Theorem 3.7`) gives $(𝑿^{\prime}𝑿 - X _ {i}X _ {i}^{\prime})^{-1} = (𝑿^{\prime}𝑿)^{-1} + (1 - h _ {ii})^{-1}(𝑿^{\prime}𝑿)^{-1}X _ {i}X _ {i}^{\prime}(𝑿^{\prime}𝑿)^{-1}$. Post-multiplying by $𝑿^{\prime}𝒀 - X _ {i}Y _ {i}$ and substituting $(𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀 = \widehat{\beta}$ and $Y _ {i} - X _ {i}^{\prime}\widehat{\beta} = \widehat{e} _ {i}$ yields $\widehat{\beta} _ {(-i)} = \widehat{\beta} - (𝑿^{\prime}𝑿)^{-1}X _ {i}Y _ {i} + (1 - h _ {ii})^{-1}(𝑿^{\prime}𝑿)^{-1}X _ {i}(X _ {i}^{\prime}\widehat{\beta} - h _ {ii}Y _ {i}) = \widehat{\beta} - (1 - h _ {ii})^{-1}(𝑿^{\prime}𝑿)^{-1}X _ {i}\widehat{e} _ {i}$, whence $\widetilde{e} _ {i} = Y _ {i} - X _ {i}^{\prime}\widehat{\beta} _ {(-i)} = \widehat{e} _ {i} + h _ {ii}(1 - h _ {ii})^{-1}\widehat{e} _ {i} = (1 - h _ {ii})^{-1}\widehat{e} _ {i}$ and $\mathrm{CV} = n^{-1}\sum _ {i=1}^{n}(1 - h _ {ii})^{-2}\widehat{e} _ {i}^{2}$ (Allen (1974)).

**Note.** The two displays preceding the formula invoke Theorem 3.7 to express $\widehat{\beta} _ {(-i)}$ and $\widetilde{e} _ i=(1-h _ {ii})^{-1}\widehat{e} _ i$ in terms of full-sample residuals and leverage. Section 28.8 Cross-Validation Criterion. Source passage: Ch_28/Ch_28.md, lines 398-400; proof lines 384-396; manuscript p. 879.

**Note (references).** (1) Allen, David M. (1974): “The relationship between variable selection and data augmentation and a method for prediction,” *Technometrics*, 16, 125-127. · [DOI 10.1080/00401706.1974.10489157](https://doi.org/10.1080/00401706.1974.10489157) (2) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch28/Criteria.lean#L15-L31)
