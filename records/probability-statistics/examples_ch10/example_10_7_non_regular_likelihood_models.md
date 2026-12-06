[Probability and Statistics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.7 non-regular likelihood models)

**Depends on:** Definition (10.7 regularity and non-regular models)

**Statement.**
For example, a model which fails the support assumption is the uniform distribution $U[0, \theta]$, as the support $[0, \theta]$ depends on $\theta$. A model which fails the boundary condition is the mixture of normals $f\left(x \mid p, \mu _ {1}, \sigma _ {1}^{2}, \mu _ {2}, \sigma _ {2}^{2}\right)=p \phi _ {\sigma _ {1}}\left(x-\mu _ {1}\right)+(1-p) \phi _ {\sigma _ {2}}\left(x-\mu _ {2}\right)$ when $p=0$ or $p=1$.

**Note (addendum).** Mathematical completion: In the uniform model $U[0, \theta]$ ($\theta _ {0} \gt 0$), the moving upper support endpoint violates DQM (van der Vaart (1998, Counterexample 7.9)) and invalidates differentiation under $\int _ {0}^{\theta}$, giving $𝔼 _ {\theta _ {0}}[S] = -1/\theta _ {0} \ne 0$ and a non-normal $O _ {p}(n^{-1})$ MLE (`Example (10.6 uniform upper endpoint)`, van der Vaart (1998, Example 5.37)). In the normal mixture $p\phi _ {\sigma _ {1}}(x - \mu _ {1}) + (1-p)\phi _ {\sigma _ {2}}(x - \mu _ {2})$ at $p _ {0} = 0$ or $p _ {0} = 1$, non-regularity combines two distinct failures: (i) $p _ {0} \in \partial[0, 1]$ lies on the boundary of the parameter space—even when $(\mu _ {1}, \sigma _ {1}^{2}) \ne (\mu _ {2}, \sigma _ {2}^{2})$ are known, projecting the Gaussian score onto the tangent cone $ℝ _ {+}$ at $p _ {0} = 0$ yields the censored half-normal limit $\sqrt{n}(\widehat{p} - 0) \xrightarrow{d} \max(Z, 0)$ with $Z \sim \mathrm{N}(0, ℐ _ {p}^{-1})$ (Chernoff (1954, Theorem 2), van der Vaart (1998, Theorem 7.12), Andrews (1999, Theorem 3))—and (ii) when $(\mu _ {1}, \sigma _ {1}^{2}, \mu _ {2}, \sigma _ {2}^{2})$ are unknown, the absent component's nuisance parameters $(\mu _ {1}, \sigma _ {1}^{2})$ (if $p _ {0} = 0$) or $(\mu _ {2}, \sigma _ {2}^{2})$ (if $p _ {0} = 1$) have identically zero score and are unidentified under the null, rendering the Fisher information matrix singular.

**Note.** Section 10.7 Score, Hessian, and Information. Source passage: Ch_10/Ch_10.md, lines 479-479; manuscript p. 204.

**Note (references).** (1) Andrews, Donald W. K. (1999): “Estimation when a parameter is on a boundary,” *Econometrica*, 67, 1341-1383. · [DOI 10.1111/1468-0262.00082](https://doi.org/10.1111/1468-0262.00082) (2) Chernoff, Herman (1954): “On the distribution of the likelihood ratio,” *The Annals of Mathematical Statistics*, 25, 573-578. · [DOI 10.1214/aoms/1177728725](https://doi.org/10.1214/aoms/1177728725) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
