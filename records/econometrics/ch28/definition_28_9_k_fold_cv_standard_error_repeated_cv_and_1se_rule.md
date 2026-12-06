[Econometrics: records](../README.md) / [`ch28`](README.md)

### Definition (28.9 K-fold CV standard error repeated CV and 1se rule)

**Depends on:** Procedure (28.9 K-fold cross-validation)

**Statement.**
A useful feature of K-fold CV is that we can calculate an approximate standard error. It is based on the approximation $\mathop{\mathrm{var}}\nolimits[\mathrm{CV}] \simeq K^{-1} \mathop{\mathrm{var}}\nolimits\left[\mathrm{CV} _ {k}\right]$ which is based on the idea that $\mathrm{CV} _ {k}$ are approximately uncorrelated acros folds. This leads to the standard error

$$
    s(\mathrm{CV})=\sqrt{\frac{1}{K(K-1)} \sum _ {k=1}^{K}\left(\mathrm{CV} _ {k}-\mathrm{CV}\right)^{2}} .
$$

This is similar to a clustered variance formula, where the folds are treated as clusters. The standard error $s$ (CV) can be reported to assess the precision of CV as an estimate of the MSFE.

One disadvantage of K-fold cross-validation is that CV can be sensitive to the initial random sorting of the observations, leading to partially arbitrary results. This problem can be reduced by a technique called **repeated CV**, which repeats the K-fold CV algorithm $M$ times (each time with a different random sorting), leading to $M$ values of CV. These are averaged to produce the repeated CV value. As $M$ increases, the randomness due to sorting is eliminated. An associated standard error can be obtained by taking the square root of the average squared standard errors.

CV model selection is typically implemented by selecting the model with the smallest value of CV. An alternative implementation is known as the **one standard error (1se) rule** and selects the most parsimonious model whose value of CV is within one standard error of the minimum CV. The (informal)
idea is that models whose value of CV is within one standard error of one another are not statistically distinguishable, and all else held equal we should lean towards parsimony. The 1se rule is the default in the popular `cv.glmnet` R function. The 1se rule is an oversmoothing choice, meaning that it leans towards higher bias and reduced variance. In contrast, for inference many econometricians recommend undersmoothing bandwidths, which means selecting a less parsimonious model than the CV minimizing choice.

**Note (addendum).** Mathematical completion: As shown by Bengio and Grandvalet (2004, Theorem 1) and Bengio and Grandvalet (2004, Theorem 2), the fold losses $\mathrm{CV} _ {1}, \dots, \mathrm{CV} _ {K}$ ($2 \le K \le n$) are *not* uncorrelated because any two training complements ($k \ne \ell$) overlap on $n - 2(n/K)$ observations: under i.i.d. data with equal fold sizes $n _ {k} = n/K$ and $𝔼[\widetilde{e} _ {i}^{4}] \lt \infty$, exchangeability gives $\mathop{\mathrm{var}}\nolimits[\mathrm{CV}] = K^{-1}\sigma _ {\mathrm{fold}}^{2} + \frac{K - 1}{K}\gamma _ {\mathrm{fold}}$ where $\sigma _ {\mathrm{fold}}^{2} = \mathop{\mathrm{var}}\nolimits[\mathrm{CV} _ {1}]$ and $\gamma _ {\mathrm{fold}} = \mathop{\mathrm{cov}}\nolimits(\mathrm{CV} _ {1}, \mathrm{CV} _ {2})$, whereas $𝔼[s(\mathrm{CV})^{2}] = K^{-1}(\sigma _ {\mathrm{fold}}^{2} - \gamma _ {\mathrm{fold}}) = \mathop{\mathrm{var}}\nolimits[\mathrm{CV}] - \gamma _ {\mathrm{fold}}$, so $s(\mathrm{CV})^{2}$ underestimates $\mathop{\mathrm{var}}\nolimits[\mathrm{CV}]$ whenever $\gamma _ {\mathrm{fold}} \gt 0$ (and no universally unbiased estimator of $\mathop{\mathrm{var}}\nolimits[\mathrm{CV}]$ exists). In repeated $K$-fold CV over $M$ conditionally i.i.d. random permutations $\pi _ {1}, \dots, \pi _ {M}$ given the sample $𝒟$, the conditional WLLN (`Theorem 6.1`) yields $M^{-1}\sum _ {m=1}^{M}\mathrm{CV}(\pi _ {m}) \xrightarrow{p} 𝔼 _ {\pi}[\mathrm{CV}(\pi) \mid 𝒟]$ as $M \to \infty$, eliminating partition-Monte-Carlo noise while retaining the irreducible sample variance $\mathop{\mathrm{var}}\nolimits(𝔼 _ {\pi}[\mathrm{CV}(\pi) \mid 𝒟]) \gt 0$.

**Note.** Defines the fold-based standard error $s(\mathrm{CV})$, repeated CV across $M$ random sortings, and the one standard error (1se) model selection rule. Section 28.9 K-Fold Cross-Validation. Source passage: Ch_28/Ch_28.md, lines 443-454; manuscript p. 880-881.

**Note (references).** (1) Bengio, Yoshua and Yves Grandvalet (2004): “No unbiased estimator of the variance of K-fold cross-validation,” *Journal of Machine Learning Research*, 5, 1089-1105. · No DOI, ISBN or JSTOR identifier found.
