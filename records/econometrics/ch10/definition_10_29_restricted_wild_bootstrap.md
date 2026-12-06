[Econometrics: records](../README.md) / [`ch10`](README.md)

### Definition (10.29 restricted wild bootstrap)

**Depends on:** Definition (10.29 wild bootstrap)

**Statement.**
For hypothesis testing improved precision can be obtained by the **restricted wild bootstrap**. Consider tests of the hypothesis $ℍ _ {0}: r(\beta)=0$. Let $\widetilde{\beta}$ be a CLS or EMD estimator of $\beta$ subject to the restriction $r(\widetilde{\beta})=0$. Let $\widetilde{e} _ {i}=Y _ {i}-X _ {i}^{\prime} \widetilde{\beta}$ be the constrained residuals. The restricted wild bootstrap algorithm generates observations as $Y _ {i}^{\ast}=X _ {i}^{\prime} \widetilde{\beta}+e _ {i}^{\ast}$ with $e _ {i}^{\ast}=\widetilde{e} _ {i} \xi _ {i}^{\ast}$. With this modification $\widetilde{\beta}$ is the true value in the bootstrap universe so the null hypothesis $ℍ _ {0}$ holds. Thus bootstrap tests are constructed the same as for the parametric bootstrap using a restricted parameter estimator.

**Note (addendum).** Mathematical completion: Under $ℍ _ 0 : r(\beta _ 0) = \theta _ 0$ (e.g. linear $𝑹'\beta _ 0 = \theta _ 0$), the restricted OLS estimator $\widetilde{\beta}$ satisfies $r(\widetilde{\beta}) = \theta _ 0$ and $\widetilde{\beta} - \beta _ 0 = O _ p(n^{-1/2})$ with restricted residuals $\widetilde{e} _ i = Y _ i - X _ i'\widetilde{\beta}$; generating $Y _ i^\ast = X _ i'\widetilde{\beta} + \widetilde{e} _ i \xi _ i^\ast$ makes $\widetilde{\beta}$ the exact bootstrap population parameter ($r(\widetilde{\beta}) = \theta _ 0$), so the bootstrap $t$/Wald statistic **is centered at $\theta _ 0 = r(\widetilde{\beta})$** ($T^\ast = (r(\widehat{\beta}^\ast) - \theta _ 0)/s(r(\widehat{\beta}^\ast)){}$) while evaluating unrestricted $\widehat{\beta}^\ast$ and unrestricted residuals $\widehat{e} _ i^\ast = Y _ i^\ast - X _ i'\widehat{\beta}^\ast$ inside $s(r(\widehat{\beta}^\ast))$ (Davidson and Flachaire (2008) show this restricted wild bootstrap substantially outperforms unrestricted wild bootstrap in finite samples because $\widetilde{e} _ i$ estimates $e _ i$ under $ℍ _ 0$ without null-violating noise in the fitted mean).

**Note.** Section 10.29 Wild Bootstrap. Source passage: Ch_10/Ch_10.md, lines 1576-1576; manuscript p. 296.

**Note (references).** (1) Davidson, Russell and Emmanuel Flachaire (2008): “The wild bootstrap, tamed at last,” *Journal of Econometrics*, 146, 162-169. · [DOI 10.1016/j.jeconom.2008.08.003](https://doi.org/10.1016/j.jeconom.2008.08.003)
