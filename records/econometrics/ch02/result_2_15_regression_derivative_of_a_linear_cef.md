[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.15 regression derivative of a linear CEF)

**Depends on:** Definition (2.15 linear CEF model), Definition (2.14 regression derivative)

**Regime.** Population conditional mean linear in its regressors. No additional moment condition stated.

**Delivers.** Marginal effects identified with the corresponding linear CEF coefficients.

**Statement.**
In the linear CEF model the regression derivative is simply the coefficient vector. That is $\nabla m(x)=\beta$. This is one of the appealing features of the linear CEF model. The coefficients have simple and natural interpretations as the marginal effects of changing one variable, holding the others constant.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof and intercept/transformation qualifications): Suppose $m(x) = x^{\prime}\beta = \sum _ {j=1}^{k} x _ {j}\beta _ {j}$ on $\mathop{\mathrm{supp}}\nolimits(ℙ _ {X}) \subseteq ℝ^{k}$ where the coordinates of $X$ are functionally independent. (1) *Proof for non-constant coordinates*: If $X _ {j}$ is continuous on an open interval slice at $x$, then $\frac{\partial}{\partial x _ {j}}(\sum _ {\ell=1}^{k} x _ {\ell}\beta _ {\ell}) = \beta _ {j}$; if $X _ {j} \in \lbrace0, 1\rbrace$ is binary with both $(x _ {-j}, 1)$ and $(x _ {-j}, 0)$ in $\mathop{\mathrm{supp}}\nolimits(ℙ _ {X})$, then $m(x _ {-j}, 1) - m(x _ {-j}, 0) = (\sum _ {\ell \ne j} x _ {\ell}\beta _ {\ell} + \beta _ {j}) - (\sum _ {\ell \ne j} x _ {\ell}\beta _ {\ell}) = \beta _ {j}$. (2) *Two qualifications on* $\nabla m(x) = \beta$: First, when $X = (X _ {1}, \ldots, X _ {k-1}, 1)^{\prime}$ includes the constant $X _ {k} \equiv 1$ as in (2.12), $X _ {k}$ is neither continuous nor ${\lbrace0, 1\rbrace}$-binary (`Definition (2.14 regression derivative)`), so the regression derivative with respect to the $(k - 1) \times 1$ non-constant covariate vector $\tilde{X} = (X _ {1}, \ldots, X _ {k-1})^{\prime}$ is the $(k - 1) \times 1$ slope subvector $(\beta _ {1}, \ldots, \beta _ {k-1})^{\prime}$ (while $\nabla m(x) = \beta \in ℝ^{k}$ literally holds when $X$ consists of $k$ genuine continuous/binary regressors without a constant). Second, if components of $X$ include nonlinear functions or cross-products of underlying variables (such as $X _ {3} = X _ {1}^{2}$ or $X _ {5} = X _ {1}X _ {2}$ in Section 2.16), one cannot vary $X _ {1}$ holding $X _ {3}$ fixed, and the chain rule replaces individual $\beta _ {j}$ entries.

**Note.** Section 2.15 Linear CEF. Source passage: Ch_02/Ch_02.md, lines 744-744; manuscript p. 30.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L612-L633)
