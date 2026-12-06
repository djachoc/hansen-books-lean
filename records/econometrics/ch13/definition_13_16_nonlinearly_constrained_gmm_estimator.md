[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.16 nonlinearly constrained GMM estimator)

**Depends on:** Definition 13.1, Definition (13.4 GMM criterion function)

**Statement.**
Nonlinear constraints on the parameters can be written as $r(\beta)=0$ for some function $r: ℝ^{k} \rightarrow ℝ^{q}$. The constraint is nonlinear if $r(\beta)$ cannot be written as a linear function of $\beta$. Least squares estimation subject to nonlinear constraints was explored in Section 8.14. In this section we introduce GMM estimation subject to nonlinear constraints.

The constrained GMM estimator minimizes the GMM criterion subject to the constraint. It is

$$
    \widehat{\beta} _ {\mathrm{cgmm}}=\underset{r(\beta)=0}{\mathop{\mathrm{argmin}}\nolimits} J(\beta) . \qquad (13.23)
$$

This is the parameter vector which makes the estimating equations as close to zero as possible with respect to the weighted quadratic distance while imposing the restriction on the parameters.

**Note (addendum).** Mathematical completion: When $r : ℝ^{k} \to ℝ^{q}$ is continuous with nonempty feasible set $B _ {r} := \lbrace b \in ℝ^{k} : r(b) = 0\rbrace \ne \emptyset$, $𝑾 \gt 0$, and $\mathop{\mathrm{rank}}\nolimits(𝒁^{\prime}𝑿) = k$, the linear IV criterion $J(b)$ is continuous and coercive ($J(b) \to +\infty$ as $\Vert b\Vert \to \infty$), so intersecting the closed set $B _ {r}$ with a sublevel set $\lbrace b \in ℝ^{k} : J(b) \le J(b _ {0})\rbrace$ ($b _ {0} \in B _ {r}$) yields a nonempty compact set; Weierstrass's theorem and the Measurable Maximum Theorem (Jennrich (1969, Lemma 2)) then guarantee Borel-measurable global minimizers without assuming $B _ {r}$ is compact. Because $B _ {r}$ is generally nonconvex (e.g., $\beta _ {1}\beta _ {2} - 1 = 0$), finite-sample global minimizers need not be unique, and Lagrange multiplier first-order conditions $\nabla _ {\beta}J(\widehat{\beta} _ {\mathrm{cgmm}}) + 2\widehat{𝑹}\widehat{\lambda} = 0$ require the linear independence constraint qualification $\mathop{\mathrm{rank}}\nolimits(\frac{\partial}{\partial\beta}r(\widehat{\beta} _ {\mathrm{cgmm}})^{\prime}) = q$ (Magnus and Neudecker (2019, Theorem 7.10)).

**Note.** Section 13.16 Nonlinear Restricted GMM. Source passage: Ch_13/Ch_13.md, lines 472-480; manuscript p. 425.

**Note (references).** (1) Jennrich, Robert I. (1969): “Asymptotic properties of non-linear least squares estimators,” *The Annals of Mathematical Statistics*, 40, 633-643. · [DOI 10.1214/aoms/1177697731](https://doi.org/10.1214/aoms/1177697731) (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)
