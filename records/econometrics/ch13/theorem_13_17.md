[Econometrics: records](../README.md) / [`ch13`](README.md)

### Theorem 13.17

**Depends on:** Definition (13.24 GMM subset endogeneity test statistic), Theorem 13.15, Assumption 12.2

**Regime.** i.i.d. linear IV observations Y = Z_1' beta_1 + Y_2' beta_2 + Y_3' beta_3 + e under Assumption 12.2 with exogenous (Z_1, Z_2), l_2 >= k_2 + k_3, rank(E[Z_2 (Y_2', Y_3')]) = k_2 + k_3, and null hypothesis H_0: E[Y_2 e] = 0, inherited: Assumption 12.2

**Delivers.** Asymptotic chi-square distribution with k_2 degrees of freedom and asymptotic size alpha for the GMM subset endogeneity C test.

**Statement.**
**Theorem 13.17** Under Assumption 12.2 and $𝔼\left[Z _ {2}\left(Y _ {2}^{\prime}, Y _ {3}^{\prime}\right)\right]$ has full rank $k _ {2}+k _ {3}$, then as $n \rightarrow \infty, C \xrightarrow[d]{ } \chi _ {k _ {2}}^{2}$. For $c$ satisfying $\alpha=1-G _ {k _ {2}}(c), ℙ\left[C\gt c \mid ℍ _ {0}\right] \longrightarrow \alpha$. The test "Reject $ℍ _ {0}$ if $C\gt c$ " has asymptotic size $\alpha$.

**Proof.**
The distribution theory for the test is a special case of the theory of overidentification testing.

**Note (addendum).** Mathematical completion (complete reduction to `Theorem 13.15` and partialed-out rank condition): Set $X = (Z _ {1}^{\prime}, Y _ {2}^{\prime}, Y _ {3}^{\prime})^{\prime} \in ℝ^{k}$ ($k = k _ {1} + k _ {2} + k _ {3}$, $k _ {2} \ge 1$), $Z _ {a} = (Z _ {1}^{\prime}, Z _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1} + \ell _ {2}}$ ($\ell _ {2} \ge k _ {2} + k _ {3}$), and $Z _ {\mathrm{full}} = (Z _ {1}^{\prime}, Z _ {2}^{\prime}, Y _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1} + \ell _ {2} + k _ {2}}$. As in `Theorem 13.16`, two explicit conditions complete the reduction: (1) Alongside `Assumption 12.2` on $(Y, X, Z _ {a})$ (which implies $𝔼\Vert Z _ {\mathrm{full}}\Vert^{4} \lt \infty$) and $ℍ _ {0} : 𝔼[Y _ {2}e] = 0$ (which implies $𝔼[Z _ {\mathrm{full}}e] = 0$), assume the augmented moment covariance $\Omega _ {\mathrm{full}} := 𝔼[Z _ {\mathrm{full}}Z _ {\mathrm{full}}^{\prime}e^{2}] \gt 0$ is nonsingular (ruling out $Y _ {2}$ lying a.s. in the linear span of $(Z _ {1}, Z _ {2}){}$). (2) By block elimination on $𝔼[Z _ {1}Z _ {1}^{\prime}] \gt 0$, $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {a}X^{\prime}]) = k _ {1} + \mathop{\mathrm{rank}}\nolimits(𝔼[\widetilde{Z} _ {2}(Y _ {2}^{\prime}, Y _ {3}^{\prime})])$ where $\widetilde{Z} _ {2} := Z _ {2} - 𝔼[Z _ {2}Z _ {1}^{\prime}] (𝔼[Z _ {1}Z _ {1}^{\prime}])^{-1}Z _ {1}$, so baseline identification requires $\mathop{\mathrm{rank}}\nolimits(𝔼[\widetilde{Z} _ {2}(Y _ {2}^{\prime}, Y _ {3}^{\prime})]) = k _ {2} + k _ {3}$ (already inherited from `Assumption 12.1` inside `Assumption 12.2` on $(Y, X, Z _ {a})$, whereas unpartialed $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {2}(Y _ {2}^{\prime}, Y _ {3}^{\prime})]) = k _ {2} + k _ {3}$ suffices alone only when $𝔼[Z _ {2}Z _ {1}^{\prime}] = 0$). Applying `Theorem 13.15` with $\ell _ {b} = k _ {2}$ when $\ell _ {2} \gt k _ {2} + k _ {3}$ (or `Theorem 13.14` when $\ell _ {2} = k _ {2} + k _ {3}$, where $\widetilde{J} = 0$ and $\widehat{J}$ has $(k _ {1} + k _ {2} + k _ {3} + k _ {2}) - (k _ {1} + k _ {2} + k _ {3}) = k _ {2}$ degrees of freedom) yields $C \xrightarrow{d} \chi _ {k _ {2}}^{2}$ and $ℙ[C \gt c \mid ℍ _ {0}] \to \alpha$ (Newey and West (1987a)).

**Note.** Section 13.24 identifies the subset endogeneity test as a special case of subset overidentification testing (Theorem 13.15) immediately before the theorem. Section 13.24 Subset Endogeneity Test. Source passage: Ch_13/Ch_13.md, lines 701-701; proof lines 699-699; manuscript p. 431.

**Note (references).** (1) Newey, Whitney K. and Kenneth D. West (1987a): “Hypothesis testing with efficient method of moments estimation,” *International Economic Review*, 28, 777-787. · [DOI 10.2307/2526578](https://doi.org/10.2307/2526578)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch13/OveridTestsAndNonlinearGMM.lean#L2691-L2810)
