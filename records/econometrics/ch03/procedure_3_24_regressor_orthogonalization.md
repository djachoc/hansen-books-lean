[Econometrics: records](../README.md) / [`ch03`](README.md)

### Procedure (3.24 regressor orthogonalization)

**Depends on:** Definition (3.8 fitted value and residual), Definition (3.24 reciprocal condition number)

**Statement.**
Ill-conditioning can often be completely eliminated by orthogonalization of the regressors. This is achieved by sequentially regressing each variable (each column in $𝑿$ ) on the preceeding variables (each preceeding column), taking the residual, and then rescaling to have a unit variance. This will produce regressors which algebraically satisfy $𝑿^{\prime} 𝑿=n 𝑰 _ {n}$ and have a condition number of $C=1$.

**Note (printed slip).** The passage prints X′X = n Iₙ for the orthogonalized regressors. X has k columns, so X′X is k × k; read X′X = n Iₖ.

**Note (addendum).** Mathematical completion: Let $𝑿 = [𝒙 _ {1} \cdots 𝒙 _ {k}] \in ℝ^{n \times k}$ ($n \ge k \ge 1$). Explicitly, sequential Gram–Schmidt residualization sets $𝒖 _ {1} := 𝒙 _ {1}$, $𝒛 _ {1} := \sqrt{n}\thinspace 𝒖 _ {1}/\Vert 𝒖 _ {1}\Vert _ {2}$, and for $j = 2, \dots, k$, $𝒖 _ {j} := 𝒙 _ {j} - \sum _ {\ell=1}^{j-1}(n^{-1}𝒛 _ {\ell}^{\prime}𝒙 _ {j})𝒛 _ {\ell}$ (the OLS residual of $𝒙 _ {j}$ on $[𝒙 _ {1} \cdots 𝒙 _ {j-1}]$) and $𝒛 _ {j} := \sqrt{n}\thinspace 𝒖 _ {j}/\Vert 𝒖 _ {j}\Vert _ {2}$, producing $𝒁 = [𝒛 _ {1} \cdots 𝒛 _ {k}]$ with $𝒁^{\prime}𝒁 = n𝑰 _ {k}$ (see printed-slip note) and $C(𝒁^{\prime}𝒁) = n/n = 1$. Two Lean-4 preconditions are essential: (1) every divisor $\Vert 𝒖 _ {j}\Vert _ {2}$ is nonzero **if and only if** $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$ (Horn and Johnson (2012, Section 0.6.4)); (2) "rescaling to have a unit variance" must be read as rescaling to unit **uncentered sample mean square** $n^{-1}\Vert 𝒖 _ {j}\Vert _ {2}^{2} = 1$, because if $𝒙 _ {1} = 𝟏 _ {n}$ is an intercept its centered sample variance is ${0}$ while $n^{-1}\Vert 𝟏 _ {n}\Vert _ {2}^{2} = 1$ (and for $j \ge 2$ when $𝒙 _ {1} = 𝟏 _ {n}$, $𝟏 _ {n}^{\prime}𝒖 _ {j} = 0$ implies $\bar{u} _ {j} = 0$ so $n^{-1}\sum _ {i=1}^{n}(u _ {ji} - \bar{u} _ {j})^{2} = n^{-1}\Vert 𝒖 _ {j}\Vert _ {2}^{2}$, whereas using degrees-of-freedom divisor $n - 1$ would give $𝒛 _ {j}^{\prime}𝒛 _ {j} = n - 1 \ne n$). In floating-point arithmetic, classical one-pass Gram–Schmidt can lose orthogonality on severely ill-conditioned $𝑿$ unless computed via modified Gram–Schmidt or Householder QR (`Result (A.17 existence of the QR decomposition)`).

**Note.** The application to powers of work experience continues in the Section 3.24 example. Section 3.24 Collinearity Errors. Source passage: Ch_03/Ch_03.md, lines 1294-1294; manuscript p. 89.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2
