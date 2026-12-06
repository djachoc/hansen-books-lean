[Econometrics: records](../README.md) / [`ch12`](README.md)

### Theorem 12.14

**Depends on:** Theorem 12.9, Definition (12.28 control function regression), Definition (12.29 control function Wald and F endogeneity tests)

**Regime.** i.i.d. regular generated-regressor regime under H_0: E[X_2 e] = 0 (equivalently alpha = 0); inherited: Theorem 12.9

**Delivers.** null convergence W ->\_d chi^2\_{k_2} and asymptotic size alpha of the robust control-function endogeneity test

**Statement.**
**Theorem 12.14** Under $ℍ _ {0}, W \underset{d}{\longrightarrow} \chi _ {k _ {2}}^{2}$. Let $c _ {1-\alpha}$ solve $ℙ\left[\chi _ {k _ {2}}^{2} \leq c _ {1-\alpha}\right]=1-\alpha$. The test "Reject $ℍ _ {0}$ if $W\gt c _ {1-\alpha}$ " has asymptotic size $\alpha$.

**Referenced equations:**

$$
    \begin{aligned}
    Y & =X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+u _ {2}^{\prime} \alpha+\nu  \qquad (12.59)\cr
    𝔼\left[X _ {1} \nu\right] & =0 \cr
    𝔼\left[X _ {2} \nu\right] & =0 \cr
    𝔼\left[u _ {2} \nu\right] & =0 .
    \end{aligned}
$$

$$
    Y _ {i}=X _ {i}^{\prime} \widehat{\beta}+\widehat{u} _ {2 i}^{\prime} \widehat{\alpha}+\widehat{\nu} _ {i} . \qquad (12.63)
$$

**Proof.**
Notice that $𝔼\left[X _ {2} e\right]=0$ if and only if $𝔼\left[u _ {2} e\right]=0$, so the hypothesis can be restated as $ℍ _ {0}: \alpha=0$ against $ℍ _ {1}: \alpha \neq 0$. Thus a natural test is based on the Wald statistic $W$ for $\alpha=0$ in the control function regression (12.28). Under Theorem 12.9, Theorem 12.10, and $ℍ _ {0}, W$ is asymptotically chi-square with $k _ {2}$ degrees of freedom. In addition, under the normal regression assumption the $F$ statistic has an exact $F\left(k _ {2}, n-k _ {1}-2 k _ {2}\right)$ distribution. We accept the null hypothesis that $X _ {2}$ is exogenous if $W$ (or F) is smaller than the critical value, and reject in favor of the hypothesis that $X _ {2}$ is endogenous if the statistic is larger than the critical value.

**Note (printed slip).** The justification paragraph cites 'the control function regression (12.28)', which is the Wald estimator; read '(12.59)' (or '(12.63)').

**Note (addendum).** Mathematical completion: State the complete `Mathlib` hypotheses omitted from the printed theorem box (Wooldridge (1995, Section 3); Rivers and Vuong (1988, Theorem 3)): assume `Assumption 12.1` holds (in particular i.i.d. $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$, $𝔼[ZZ^{\prime}] \gt 0$, full-rank relevance $\mathop{\mathrm{rank}}\nolimits(𝔼[ZX^{\prime}]) = k$—equivalently $\mathop{\mathrm{rank}}\nolimits(\Gamma _ {22}) = k _ {2}$—and maintained instrument exogeneity $𝔼[Z e] = 0$), together with finite fourth moments $𝔼[Y^{4}] \lt \infty$, $𝔼\Vert X\Vert^{4} \lt \infty$, $𝔼\Vert Z\Vert^{4} \lt \infty$, reduced-form non-degeneracy $\Sigma _ {22} := 𝔼[u _ {2}u _ {2}^{\prime}] \gt 0$, and positive-definite null asymptotic covariance $𝑽 _ {\alpha}^{H _ {0}} \gt 0$ (implied, e.g., by $𝔼[\widetilde{D}\widetilde{D}^{\prime}e^{2}] \gt 0$ for $\widetilde{D} := (X _ {1}^{\prime}, X _ {2}^{\prime}, u _ {2}^{\prime})^{\prime}$). Complete step-by-step proof reducing (12.63) rigorously to `Theorem 12.9`: (1) *Equivalence of* $ℍ _ {0} : 𝔼[X _ {2}e] = 0$ *and* $\alpha = 0$: Under the maintained condition $𝔼[Z e] = 0$, $X _ {2} = \Gamma _ {12}^{\prime}Z _ {1} + \Gamma _ {22}^{\prime}Z _ {2} + u _ {2}$ yields $𝔼[X _ {2}e] = \Gamma _ {12}^{\prime}𝔼[Z _ {1}e] + \Gamma _ {22}^{\prime}𝔼[Z _ {2}e] + 𝔼[u _ {2}e] = 𝔼[u _ {2}e]$; since $\Sigma _ {22} \gt 0$, $\alpha = \Sigma _ {22}^{-1}𝔼[u _ {2}e] = 0 \iff 𝔼[u _ {2}e] = 0 \iff 𝔼[X _ {2}e] = 0$, and under $ℍ _ {0}$ we have $\nu = e - u _ {2}^{\prime}\cdot 0 = e$. (2) *Exact embedding into `Theorem 12.9`*: Notice that $\widehat{u} _ {2i} = X _ {2i} - \widehat{\Gamma}^{\prime}Z _ {i}$ depends on *both* $X _ {2i}$ and $Z _ {i}$ (not $Z _ {i}$ alone!). Under $ℍ _ {0} : 𝔼[X _ {2}e] = 0$ combined with $𝔼[Z e] = 0$, define the expanded exogenous vector $\widetilde{Z} _ {i} := (X _ {2i}^{\prime}, Z _ {i}^{\prime})^{\prime} \in ℝ^{k _ {2} + \ell}$, which satisfies $𝔼[\widetilde{Z} _ {i}e _ {i}] = (𝔼[X _ {2}e]^{\prime}, 𝔼[Ze]^{\prime})^{\prime} = 0$ and $𝔼\Vert\widetilde{Z}\Vert^{4} \le 8𝔼\Vert X _ {2}\Vert^{4} + 8𝔼\Vert Z\Vert^{4} \lt \infty$! Then the control-function regressor vector $\widehat{D} _ {i} := (X _ {1i}^{\prime}, X _ {2i}^{\prime}, \widehat{u} _ {2i}^{\prime})^{\prime} = \widehat{𝑨} _ {\mathrm{cf}}^{\prime}\widetilde{Z} _ {i}$ *is* an exact linear generated regressor from $\widetilde{Z} _ {i}$, where $\widehat{𝑨} _ {\mathrm{cf}} \xrightarrow{p} 𝑨 _ {\mathrm{cf}}$ with $𝑨 _ {\mathrm{cf}}^{\prime}\widetilde{Z} _ {i} = \widetilde{D} _ {i} = (X _ {1i}^{\prime}, X _ {2i}^{\prime}, u _ {2i}^{\prime})^{\prime}$! (3) *Proof that* $𝔼[\widetilde{D}\widetilde{D}^{\prime}] \gt 0$ *requires* $\mathop{\mathrm{rank}}\nolimits(\Gamma _ {22}) = k _ {2}$: For $c = (c _ {1}^{\prime}, c _ {2}^{\prime}, c _ {3}^{\prime})^{\prime} \in ℝ^{k _ {1} + 2k _ {2}}$, $\widetilde{D}^{\prime}c = Z _ {1}^{\prime}(c _ {1} + \Gamma _ {12}c _ {2}) + Z _ {2}^{\prime}\Gamma _ {22}c _ {2} + u _ {2}^{\prime}(c _ {2} + c _ {3})$; since $Z \perp u _ {2}$ in $L^{2}$ with $𝔼[ZZ^{\prime}] \gt 0$ and $\Sigma _ {22} \gt 0$, $𝔼[(\widetilde{D}^{\prime}c)^{2}] = 0 \iff c _ {2} + c _ {3} = 0$, $\Gamma _ {22}c _ {2} = 0$, and $c _ {1} + \Gamma _ {12}c _ {2} = 0$, which forces $c = 0$ *if and only if* $\mathop{\mathrm{rank}}\nolimits(\Gamma _ {22}) = k _ {2}$! (Counterexample if $\mathop{\mathrm{rank}}\nolimits(\Gamma _ {22}) = k _ {2}$ is dropped: if $\Gamma _ {22} = 0$, $u _ {2} = X _ {2} - \Gamma _ {12}^{\prime}X _ {1}$ is collinear with $(X _ {1}, X _ {2})$ in the population so $𝔼[\widetilde{D}\widetilde{D}^{\prime}]$ is singular and $W$ fails to converge to $\chi _ {k _ {2}}^{2}$!) Applying `Theorem 12.9` to $(Y _ {i}, \widetilde{Z} _ {i}, \widehat{𝑨} _ {\mathrm{cf}})$ under $\alpha = 0$ immediately yields $W \xrightarrow{d} \chi _ {k _ {2}}^{2}$ and $ℙ(W \gt c _ {1-\alpha} \mid ℍ _ {0}) \to \alpha$.

**Note.** The paragraph preceding (12.63) establishes the equivalence of $ℍ _ 0: 𝔼[X _ 2 e] = 0$ with $ℍ _ 0: \alpha = 0$ and invokes Theorem 12.9. Section 12.29 Endogeneity Tests. Source passage: Ch_12/Ch_12.md, lines 2059-2059; proof lines 2043-2043; manuscript p. 373.

**Note (references).** (1) Rivers, Douglas and Quang H. Vuong (1988): “Limited information estimators and exogeneity tests for simultaneous probit models,” *Journal of Econometrics*, 39, 347-366. · [DOI 10.1016/0304-4076(88)90063-2](https://doi.org/10.1016/0304-4076%2888%2990063-2) (2) Wooldridge, Jeffrey M. (1995): “Score diagnostics for linear models estimated by two stage least squares,” in *Advances in Econometrics and Quantitative Economics: Essays in Honor of Professor C. R. Rao*, G. S. Maddala, Peter C. B. Phillips, and T. N. Srinivasan (editors), 66-87. Blackwell. · [ISBN 1-55786-382-2](https://openlibrary.org/isbn/1557863822)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch12/GeneratedRegressors.lean#L3588-L4210)
