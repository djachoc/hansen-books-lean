[Probability and Statistics: records](../README.md) / [`ch10`](README.md)

### Result (10.18 consistency for the pseudo-true parameter)

**Depends on:** Theorem 10.8, Definition 10.12, Theorem 10.14

**Regime.** i.i.d. approximating model with a unique pseudo-true maximizer, inherited: Theorem 10.8.

**Delivers.** Consistency of the MLE for the pseudo-true parameter.

**Statement.**
We have shown that the MLE is an analog estimator of the pseudo-true value. Therefore the MLE will be consistent for the pseudo-true value if the assumptions of Theorem 10.8 hold.

**Proof.**
This shows that the pseudo-true parameter, just like the true parameter, is an analog of the MLE which maximizes the sample analog of $\ell(\theta)$. The finite-sample analog of the pseudo-true parameter is thus the MLE. Consequently, the MLE is the natural analog estimator of the pseudo-true parameter

The most important condition for this extension is that $\theta _ {0}$ is a unique maximum. Under mis-specification this is a strong assumption as it is possible that multiple sets of parameters could be equivalently good approximations.

**Note (addendum).** Mathematical completion: Observe that `Theorem 10.8` and its proof never invoke correct specification ($f(x) = f(x \mid \theta _ {0}){}$), so under assumptions 1–5 of `Theorem 10.8`—with $\theta _ {0} \in \Theta$ defined as the unique global maximizer of $\ell(\theta) = 𝔼[\log f(X \mid \theta)]$, i.e., White (1982, Theorem 2.2) and `hansen_2022_econometrics :: Theorem 22.3`—consistency $\widehat{\theta} \xrightarrow{p} \theta _ {0}$ holds directly under mis-specification even without finite differential entropy of the true density; when $\int _ {𝒳} f\vert\log f\vert\thinspace d\mu \lt \infty$, `Theorem 10.14` identifies this unique maximizer with the unique KLIC-minimizing pseudo-true parameter of `Definition 10.12`.

**Note.** The preceding section identifies the population objective. The remainder of the opening paragraph singles out uniqueness when applying the consistency theorem. Section 10.18 Distribution of the MLE under Mis-Specification. Source passage: Ch_10/Ch_10.md, lines 1051-1051; proof lines 1043-1043, 1052-1052; manuscript p. 215.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) White, Halbert (1982): “Maximum likelihood estimation of misspecified models,” *Econometrica*, 50, 1-25. · [DOI 10.2307/1912526](https://doi.org/10.2307/1912526)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch10/ConsistencyAndClassical.lean#L464-L515). Also: [`result_10_18_consistency_pseudo_true_parameter`](../../../lean/Hansen_PSE/Ch10/ConsistencyAndClassical.lean#L290-L436)
