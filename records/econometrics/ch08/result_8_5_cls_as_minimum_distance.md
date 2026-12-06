[Econometrics: records](../README.md) / [`ch08`](README.md)

### Result (8.5 CLS as minimum distance)

**Depends on:** Definition (8.2 constrained least squares), Definition (8.5 minimum distance estimator)

**Regime.** deterministic sample algebra with the indicated inverses, no moment condition, with the sample regressor second moment as weight

**Delivers.** Equality of the CLS estimator and the minimum distance estimator with the sample regressor second moment as weight.

**Statement.**
The CLS estimator is the special case when $\widehat{𝑾}=\widehat{𝑸} _ {X X}$ and we write this criterion function as

$$
    J^{0}(\beta)=n(\widehat{\beta}-\beta)^{\prime} \widehat{𝑸} _ {X X}(\widehat{\beta}-\beta) . \qquad (8.20)
$$

**Proof.**
To see the equality of CLS and minimum distance rewrite the least squares criterion as follows. Substitute the unconstrained least squares fitted equation $Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{e} _ {i}$ into $\mathop{\mathrm{SSE}}\nolimits(\beta)$ to obtain

$$
    \begin{aligned}
    \mathop{\mathrm{SSE}}\nolimits(\beta) & =\sum _ {i=1}^{n}\left(Y _ {i}-X _ {i}^{\prime} \beta\right)^{2} \cr
    & =\sum _ {i=1}^{n}\left(X _ {i}^{\prime} \widehat{\beta}+\widehat{e} _ {i}-X _ {i}^{\prime} \beta\right)^{2} \cr
    & =\sum _ {i=1}^{n} \widehat{e} _ {i}^{2}+(\widehat{\beta}-\beta)^{\prime}\left(\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}\right)(\widehat{\beta}-\beta) \cr
    & =n \widehat{\sigma}^{2}+J^{0}(\beta) \qquad (8.21)
    \end{aligned}
$$

where the third equality uses the fact that $\sum _ {i=1}^{n} X _ {i} \widehat{e} _ {i}=0$, and the last line uses $\sum _ {i=1}^{n} X _ {i} X _ {i}^{\prime}=n \widehat{𝑸} _ {X X}$. The expression (8.21) only depends on $\beta$ through $J^{0}(\beta)$. Thus minimization of $\mathop{\mathrm{SSE}}\nolimits(\beta)$ and $J^{0}(\beta)$ are equivalent, and hence $\widetilde{\beta} _ {\mathrm{md}}=\widetilde{\beta} _ {\mathrm{cls}}$ when $\widehat{𝑾}=\widehat{𝑸} _ {X X}$.

**Note (addendum).** Mathematical completion: Requires $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (so $\widehat{𝑸} _ {XX} = n^{-1}𝑿^{\prime}𝑿 \gt 0$ is symmetric positive definite and $\widehat{\beta} = (𝑿^{\prime}𝑿)^{-1}𝑿^{\prime}𝒀$ is uniquely defined) and a nonempty constraint set ($B \ne \emptyset$, e.g. $\mathop{\mathrm{rank}}\nolimits(𝑹) = q \le k$). In the third line of (8.21), expanding $\sum _ {i=1}^{n}(\widehat{e} _ {i} + X _ {i}^{\prime}(\widehat{\beta} - \beta))^{2} = \sum _ {i=1}^{n}\widehat{e} _ {i}^{2} + 2(\widehat{\beta} - \beta)^{\prime}\sum _ {i=1}^{n}X _ {i}\widehat{e} _ {i} + (\widehat{\beta} - \beta)^{\prime}(\sum _ {i=1}^{n}X _ {i}X _ {i}^{\prime})(\widehat{\beta} - \beta)$ eliminates the cross term identically for *all* $\beta \in ℝ^{k}$ via the unrestricted OLS normal equation $\sum _ {i=1}^{n}X _ {i}\widehat{e} _ {i} = 𝑿^{\prime}(𝒀 - 𝑿\widehat{\beta}) = 0$ (`Theorem 3.1`). Because $\mathop{\mathrm{SSE}}\nolimits(\beta) = n\widehat{\sigma}^{2} + J^{0}(\beta)$ holds on all of $ℝ^{k}$ with $n\widehat{\sigma}^{2}$ free of $\beta$, $\mathop{\mathrm{argmin}}\nolimits _ {\beta \in S}\mathop{\mathrm{SSE}}\nolimits(\beta) = \mathop{\mathrm{argmin}}\nolimits _ {\beta \in S}J^{0}(\beta)$ holds for *every* constraint subset $S \subseteq ℝ^{k}$, including the nonlinear equality constraints in (8.45)–(8.46) and inequality constraints in (8.50)–(8.51).

**Note.** Section 8.5 expands the residual sum of squares and uses the unrestricted least-squares normal equations. Section 8.5 Minimum Distance. Source passage: Ch_08/Ch_08.md, lines 348-352; proof lines 354-365; manuscript p. 203.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch08/FiniteSampleCLSAndMD.lean#L1513-L1537)
