[Econometrics: records](../README.md) / [`ch05`](README.md)

### Result (5.14 normal regression information matrix)

**Depends on:** Definition (5.14 likelihood scores), Exercise 5.11

**Regime.** Independent observations in the normal regression model, conditional on the design with invertible regressor cross-product. Inherited: Definition (5.5 normal regression model).

**Delivers.** Conditional information matrix for the coefficient and variance parameters.

**Statement.**
It follows that the information matrix is

$$
    ℐ=\mathop{\mathrm{var}}\nolimits\left[\begin{array}{c}
    \frac{\partial}{\partial\beta}\ell(\beta,\sigma^{2})\cr
    \frac{\partial}{\partial\sigma^{2}}\ell(\beta,\sigma^{2})
    \end{array}\thinspace\middle\vert\thinspace 𝑿\right]
    =\left(\begin{array}{cc}
    \frac{1}{\sigma^{2}}𝑿^{\prime}𝑿 & 0\cr
    0 & \frac{2\sigma^{4}}{n}
    \end{array}\right) \qquad (5.20)
$$

(see Exercise 5.11).

**Proof.** Not proved in source. The book says: “(see Exercise 5.11).”

**Note (printed slip).** Equation (5.20) prints $\frac{2 \sigma^{4}}{n}$ as the lower-right entry of the information matrix. Read $\frac{n}{2 \sigma^{4}}$: the $\sigma^{2}$ score $\frac{1}{2 \sigma^{4}} \sum _ {i=1}^{n}\left(e _ {i}^{2}-\sigma^{2}\right)$ has variance $n /\left(2 \sigma^{4}\right)$, and $2 \sigma^{4} / n$ is its inverse, the entry of the Cramér-Rao bound displayed next.

**Note (addendum).** Mathematical completion (omitted proof of block-diagonal Fisher information): Assume mutually independent observations in `Definition (5.5 normal regression model)` with $n \ge 1$ and $\sigma^{2} \gt 0$, so conditional on $𝑿$, $e _ {1}, \dots, e _ {n}$ are i.i.d. $\mathrm{N}(0, \sigma^{2})$ (in (5.20), $\ell(\beta, \sigma^{2})$ denotes $\ell _ {n}(\beta, \sigma^{2})$, and as noted in the slip remark, the lower-right entry is $\frac{n}{2\sigma^{4}}$). Write $S _ {\beta} := \frac{\partial}{\partial\beta}\ell _ {n}(\beta, \sigma^{2}) = \sigma^{-2}𝑿'𝒆$ and $S _ {\sigma^{2}} := \frac{\partial}{\partial\sigma^{2}}\ell _ {n}(\beta, \sigma^{2}) = \frac{1}{2\sigma^{4}}\sum _ {i=1}^{n}(e _ {i}^{2} - \sigma^{2})$, both having conditional expectation zero given $𝑿$. (1) *Upper-left* $k \times k$ *block*: $\mathop{\mathrm{var}}\nolimits[S _ {\beta} \mid 𝑿] = \sigma^{-4}𝑿'\mathop{\mathrm{var}}\nolimits[𝒆 \mid 𝑿]𝑿 = \sigma^{-4}𝑿'(\sigma^{2}𝑰 _ {n})𝑿 = \sigma^{-2}𝑿'𝑿$. (2) *Off-diagonal blocks*: $\mathop{\mathrm{cov}}\nolimits(S _ {\beta}, S _ {\sigma^{2}} \mid 𝑿) = \frac{1}{2\sigma^{6}}\sum _ {i=1}^{n}\sum _ {j=1}^{n} X _ {i}𝔼[e _ {i}(e _ {j}^{2} - \sigma^{2}) \mid 𝑿]$; for $i \ne j$, conditional independence gives $𝔼[e _ {i} \mid 𝑿]𝔼[e _ {j}^{2} - \sigma^{2} \mid 𝑿] = 0$, while for $i = j$, writing $e _ {i} = \sigma Z _ {i}$ ($Z _ {i} \sim \mathrm{N}(0, 1){}$) and applying item 2 of `Theorem 5.1` ($𝔼[Z _ {i}^{3}] = 𝔼[Z _ {i}] = 0$) gives $𝔼[e _ {i}^{3} - \sigma^{2}e _ {i} \mid 𝑿] = 0$, so $\mathop{\mathrm{cov}}\nolimits(S _ {\beta}, S _ {\sigma^{2}} \mid 𝑿) = 𝟎$. (3) *Lower-right* ${1 \times 1}$ *block*: Conditional independence across $i$ gives $\mathop{\mathrm{var}}\nolimits[S _ {\sigma^{2}} \mid 𝑿] = \frac{1}{4\sigma^{8}}\sum _ {i=1}^{n}\mathop{\mathrm{var}}\nolimits[e _ {i}^{2} \mid 𝑿]$; since $e _ {i}^{2} = \sigma^{2}Z _ {i}^{2}$ with $𝔼[Z _ {i}^{2}] = 1$ and $𝔼[Z _ {i}^{4}] = 3!! = 3$ by item 3 of `Theorem 5.1`, $\mathop{\mathrm{var}}\nolimits[e _ {i}^{2} \mid 𝑿] = \sigma^{4}(3 - 1^{2}) = 2\sigma^{4}$, yielding $\mathop{\mathrm{var}}\nolimits[S _ {\sigma^{2}} \mid 𝑿] = \frac{2n\sigma^{4}}{4\sigma^{8}} = \frac{n}{2\sigma^{4}}$ (matching $-𝔼[\nabla _ {\theta}^{2}\ell _ {n}(\beta, \sigma^{2}) \mid 𝑿]$ by `hansen_2022_probabilitystatistics :: Theorem 10.5`). Furthermore, when $(Y _ {i}, X _ {i}) _ {i=1}^{n}$ are i.i.d. with $𝔼\Vert X\Vert^{2} \lt \infty$ and regressor law variation-free of $(\beta, \sigma^{2})$, $𝔼[S _ {n} \mid 𝑿] = 𝟎$ and the law of total variance yield the *unconditional* Fisher information $ℐ _ {\mathrm{unc}}(\beta, \sigma^{2}) = 𝔼[\mathop{\mathrm{var}}\nolimits(S _ {n} \mid 𝑿)] = \mathop{\mathrm{diag}}\nolimits\bigl(\sigma^{-2}𝔼[𝑿'𝑿],\thinspace \frac{n}{2\sigma^{4}}\bigr) = n\mathop{\mathrm{diag}}\nolimits\bigl(\sigma^{-2}𝔼[XX'],\thinspace \frac{1}{2\sigma^{4}}\bigr)$.

**Note.** The book defers the proof to Exercise 5.11, which is marked UNVERIFIED (an exercise posed without a solution). Section 5.14 Information Bound for Normal Regression. Source passage: Ch_05/Ch_05.md, lines 679-692; manuscript p. 153.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch05/ExactInferenceAndCRLB.lean#L3430-L3455)
