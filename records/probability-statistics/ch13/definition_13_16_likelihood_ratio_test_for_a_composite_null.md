[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition (13.16 likelihood ratio test for a composite null)

**Depends on:** Definition 13.4

**Statement.**
In this section we focus on parametric examples where likelihood analysis applies. Assume that $X$ has a known parametric distribution with vector-valued parameter $\beta \in ℝ^{k}$. (In the case of the normal distribution, $\beta=\left(\mu, \sigma^{2}\right)$.) Let $\ell _ {n}(\beta)$ be the log-likelihood function. For some real-valued parameter $\theta=h(\beta)$ the null and alternative hypotheses are $ℍ _ {0}: \theta=\theta _ {0}$ and $ℍ _ {1}: \theta \neq \theta _ {0}$.

First consider estimation of $\beta$ under $ℍ _ {1}$. The latter is straightforward. It is the unconstrained MLE

$$
    \widehat{\beta}=\underset{\beta}{\mathop{\mathrm{argmax}}\nolimits} \ell _ {n}(\beta) .
$$

Second consider estimation under $ℍ _ {0}$. This is MLE subject to the contraint $h(\beta)=\theta _ {0}$. This is

$$
    \widetilde{\beta}=\underset{h(\beta)=\theta _ {0}}{\mathop{\mathrm{argmax}}\nolimits} \ell _ {n}(\beta) .
$$

We use the notation $\widetilde{\beta}$ to refer to constrained estimation. By construction the constrained estimator satisfies the null hypothesis $h(\widetilde{\beta})=\theta _ {0}$.

The likelihood ratio statistic for $ℍ _ {0}$ against $ℍ _ {1}$ is twice the difference in the log-likelihood function evaluated at the two estimators. This is

$$
    \mathrm{LR} _ {n}=2\left(\ell _ {n}(\widehat{\beta})-\ell _ {n}(\widetilde{\beta})\right) .
$$

This likelihood ratio statistic is necessarily non-negative since the unrestricted maximum cannot be smaller than the restricted maximum. The test rejects $ℍ _ {0}$ in favor of $ℍ _ {1}$ if $\mathrm{LR} _ {n}\gt c$ for some $c$.

**Note (addendum).** Mathematical completion (Wilks (1938); Neyman (1959, Theorem 1); Newey and McFadden (1994, Theorem 9.2); van der Vaart (1998, Theorem 16.7)): Let $ℬ \subseteq ℝ^{k}$ be the ambient parameter space (e.g., $ℬ = ℝ \times (0, \infty)$ for $\beta = (\mu, \sigma^{2}){}$) with nonempty null manifold $ℬ _ {0} := \lbrace\beta \in ℬ : h(\beta) = \theta _ {0}\rbrace \ne \emptyset$. Defining $\mathrm{LR} _ {n} := 2(\sup _ {\beta \in ℬ} \ell _ {n}(\beta) - \sup _ {\beta \in ℬ _ {0}} \ell _ {n}(\beta)) \ge 0$ (`hansen_2022_econometrics :: Definition (9.11 criterion-based statistic)`) guarantees nonnegativity without assuming unique maximizers and preserves exact finite-sample invariance under bijective reparameterizations of $\beta$ and equivalent constraint representations of $ℬ _ {0}$. More generally, for $q$ smooth restrictions $r(\beta) := h(\beta) - \theta _ {0} = 0 \in ℝ^{q}$ ($1 \le q \le k$), under the regular i.i.d. MLE conditions of `Theorem 10.9` at a true null $\beta _ {0} \in \mathop{\mathrm{int}}\nolimits(ℬ) \cap ℬ _ {0}$ with Information Matrix Equality $ℐ(\beta _ {0}) = ℋ(\beta _ {0}) \gt 0$, $r \in C^{1}$ near $\beta _ {0}$ with **full row rank Jacobian** $𝑹(\beta _ {0}) := \frac{\partial}{\partial \beta^{\prime}}r(\beta _ {0}) \in ℝ^{q \times k}$ ($\mathop{\mathrm{rank}}\nolimits(𝑹(\beta _ {0})) = q$, ensuring $𝑹(\beta _ {0})ℐ(\beta _ {0})^{-1}𝑹(\beta _ {0})^{\prime} \gt 0$), $\widehat{\beta}, \widetilde{\beta} \xrightarrow{p} \beta _ {0}$ (Newey and McFadden (1994, Theorem 9.1)), and locally uniform Hessian consistency, second-order Taylor and Lagrange-multiplier expansions yield $\mathrm{LR} _ {n} = W _ {n} + o _ {p}(1) = \mathrm{LM} _ {n} + o _ {p}(1) \xrightarrow{d} \chi _ {q}^{2}$ under $\beta _ {0}$ ($q = 1$ for scalar $h(\beta){}$), where $W _ {n} := n\thinspace r(\widehat{\beta})^{\prime}(𝑹(\widehat{\beta})\widehat{ℋ} _ {\beta}^{-1}𝑹(\widehat{\beta})^{\prime})^{-1}r(\widehat{\beta})$ (`hansen_2022_econometrics :: Definition (9.9 Wald statistic)`) and $\mathrm{LM} _ {n} := (\frac{1}{\sqrt{n}}\frac{\partial}{\partial \beta}\ell _ {n}(\widetilde{\beta}))^{\prime}\widetilde{ℋ} _ {\beta}^{-1}(\frac{1}{\sqrt{n}}\frac{\partial}{\partial \beta}\ell _ {n}(\widetilde{\beta}))$ (`hansen_2022_econometrics :: Definition (9.16 score statistic)`). Under Pitman local alternatives $\beta _ {n} = \beta _ {0} + \delta/\sqrt{n}$, all three converge in distribution to $\chi _ {q}^{2}(\lambda)$ with $\lambda = (𝑹(\beta _ {0})\delta)^{\prime}(𝑹(\beta _ {0})ℐ(\beta _ {0})^{-1}𝑹(\beta _ {0})^{\prime})^{-1}(𝑹(\beta _ {0})\delta)$ (`hansen_2022_econometrics :: Theorem 9.11`); for $q = 1$ the two-sided tests attain the optimal local asymptotic power within the symmetric class $C _ {s}(\alpha)$ of two-sided nuisance-orthogonal $C(\alpha)$ tests (Neyman (1959, Theorem 4)). Under misspecification where $ℐ(\beta _ {0}) \ne ℋ(\beta _ {0})$, however, $\mathrm{LR} _ {n}$ converges to a non-standard weighted sum $\sum _ {j=1}^{q}\mu _ {j}\chi _ {1,j}^{2}$ (Kent (1982, Theorem 3.1)).

**Note.** The restriction is imposed on the function h of the model parameter β. The unrestricted and restricted maximizers define the two likelihood values. Section 13.16 Composite Null Hypothesis. Source passage: Ch_13/Ch_13.md, lines 618-640; manuscript p. 290-291.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Kent, John T. (1982): “Robust properties of likelihood ratio tests,” *Biometrika*, 69, 19-27. · [DOI 10.1093/biomet/69.1.19](https://doi.org/10.1093/biomet/69.1.19) (3) Newey, Whitney K. and Daniel L. McFadden (1994): “Large sample estimation and hypothesis testing,” in Robert Engle and Daniel McFadden (editors), *Handbook of Econometrics*, Volume 4, 2111-2245, North Holland. · [DOI 10.1016/s1573-4412(05)80005-4](https://doi.org/10.1016/s1573-4412%2805%2980005-4) (4) Neyman, Jerzy (1959): “Optimal asymptotic tests of composite statistical hypotheses,” in Ulf Grenander (editor) *Probability and Statistics: The Harald Cramér Volume*, 213-234, Almqvist & Wiksell and Wiley. · No DOI, ISBN or JSTOR identifier found. (5) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256) (6) Wilks, S. S. (1938): “The large-sample distribution of the likelihood ratio for testing composite hypotheses,” *The Annals of Mathematical Statistics*, 9, 60-62. · [DOI 10.1214/aoms/1177732360](https://doi.org/10.1214/aoms/1177732360)
