[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Theorem 10.10

**Depends on:** Theorem 10.9, Definition 10.10

**Regime.** i.i.d. maximum likelihood estimation, inherited: Theorem 10.9.

**Delivers.** Asymptotic Cramér-Rao efficiency of the MLE.

**Statement.**
**Theorem 10.10** Under the conditions of Theorem 10.9 the MLE is asymptotically Cramér-Rao efficient.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem 10.10 and Hájek–Le Cam regularity verification): Under the assumptions of `Theorem 10.9`, $ℋ _ {\theta} \gt 0$ and $ℐ _ {\theta} = ℋ _ {\theta}$ imply that $ℐ _ {\theta}$ is symmetric positive definite, so $ℐ _ {\theta}^{-1} \gt 0$ exists, and Step 3 of `Theorem 10.9` gives the asymptotically linear expansion $\sqrt{n}(\widehat{\theta} - \theta _ {0}) = ℐ _ {\theta}^{-1}\frac{1}{\sqrt{n}}\sum _ {i=1}^{n} s(X _ {i}, \theta _ {0}) + o _ {P _ {\theta _ {0}}}(1) \xrightarrow{d} Z \sim \mathrm{N}(0, ℐ _ {\theta}^{-1})$. Since $Z \sim \mathrm{N}(0, ℐ _ {\theta}^{-1})$ has $𝔼\Vert Z\Vert^{2} = \mathop{\mathrm{tr}}\nolimits(ℐ _ {\theta}^{-1}) \lt \infty$, $𝔼[Z] = 0$, and $\mathop{\mathrm{var}}\nolimits[Z] = ℐ _ {\theta}^{-1}$, $\widehat{\theta}$ satisfies `Definition 10.10`. Moreover, when the model is DQM at $\theta _ {0}$ (van der Vaart (1998, Lemma 7.6)), Le Cam's third lemma and the efficient influence function $\psi _ {\text{eff}} = ℐ _ {\theta}^{-1}S$ imply that under every local alternative $\theta _ {n} = \theta _ {0} + h/\sqrt{n}$ ($h \in ℝ^{m}$), $\sqrt{n}(\widehat{\theta} - \theta _ {n}) \xrightarrow{d} _ {P _ {\theta _ {n}}^{\otimes n}} \mathrm{N}(0, ℐ _ {\theta}^{-1})$ (van der Vaart (1998, Theorem 5.39)), certifying that $\widehat{\theta}$ is locally regular and achieves the convolution and local asymptotic minimax bounds of van der Vaart (1998, Theorem 8.8) and van der Vaart (1998, Theorem 8.11) (as well as GMM efficiency in Newey and McFadden (1994, Theorem 5.1) and RAL efficiency in Tsiatis (2006, Theorem 3.5)). Note also the commentary's crucial distinction between limiting variance $\mathop{\mathrm{var}}\nolimits[Z]$ and finite-sample $\mathop{\mathrm{var}}\nolimits[\sqrt{n}(\widehat{\theta} - \theta _ {0})]$: in `Example (10.5 exponential rate transformation)`, for $n = 1$ with $X _ {1} \sim \mathrm{Exponential}(\lambda _ {0})$, $\widehat{\beta} = 1/X _ {1}$ has $𝔼[\widehat{\beta}] = +\infty$, whereas for all $n \ge 3$ it has finite variance and $\sqrt{n}(\widehat{\beta} - \beta _ {0}) \xrightarrow{d} \mathrm{N}(0, \beta _ {0}^{2})$.

**Note.** Theorem 10.9 gives the limiting distribution that meets Definition 10.10. Section 10.14 Asymptotic Cramér-Rao Efficiency. Source passage: Ch_10/Ch_10.md, lines 877-877; manuscript p. 211.

**Note (references).** (1) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (2) Tsiatis, A.A. (2006). "Semiparametric Theory and Missing Data." Springer Series in Statistics. Springer, New York. -- Chapter 1, Introduction to Semiparametric Models. · [DOI 10.1007/0-387-37345-4](https://doi.org/10.1007/0-387-37345-4) · ISBN 978-0-387-32448-7 (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/AsymptoticNormalityAndVariance.lean#L1640-L1705). Also: [`theorem_10_10`](../../../lean/Hansen_PSE/Ch10/AsymptoticNormalityAndVariance.lean#L714-L779)
