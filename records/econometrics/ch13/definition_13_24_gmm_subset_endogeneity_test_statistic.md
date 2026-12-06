[Econometrics: records](../README.md) / [`ch13`](README.md)

### Definition (13.24 GMM subset endogeneity test statistic)

**Depends on:** Definition (13.22 GMM subset overidentification statistic), Definition (13.23 GMM endogeneity test statistic)

**Statement.**
In Section 12.30 we introduced subset endogeneity tests for 2SLS estimation. GMM tests are simple to implement as subset overidentification tests. The model is $Y=Z _ {1}^{\prime} \beta _ {1}+Y _ {2}^{\prime} \beta _ {2}+Y _ {3}^{\prime} \beta _ {3}+e$ with $𝔼[Z e]=0$ where the instrument vector is $Z=\left(Z _ {1}, Z _ {2}\right)$. The $k _ {3} \times 1$ variables $Y _ {3}$ are treated as endogenous and the $k _ {2} \times 1$ variables $Y _ {2}$ are treated as potentially endogenous. The hypothesis to test is that $Y _ {2}$ is exogenous, or $ℍ _ {0}: 𝔼\left[Y _ {2} e\right]=0$ against $ℍ _ {1}: 𝔼\left[Y _ {2} e\right] \neq 0$. The test requires that $\ell _ {2} \geq\left(k _ {2}+k _ {3}\right)$ so that the model can be estimated under $ℍ _ {1}$.

The GMM test is constructed as follows. First, estimate the model by efficient GMM using $\left(Z _ {1}, Z _ {2}\right)$ as instruments for $\left(Z _ {1}, Y _ {2}, Y _ {3}\right)$. Let $\widetilde{J}$ denote the resulting GMM criterion. Second, estimate the model by efficient GMM using $\left(Z _ {1}, Z _ {2}, Y _ {2}\right)$ as instruments for $\left(Z _ {1}, Y _ {2}, Y _ {3}\right)$. Let $\widehat{J}$ denote the resulting GMM criterion. The test statistic is the difference in the criterion functions: $C=\widehat{J}-\widetilde{J}$.

**Note (addendum).** Mathematical completion: With $X = (Z _ {1}^{\prime}, Y _ {2}^{\prime}, Y _ {3}^{\prime})^{\prime} \in ℝ^{k _ {1} + k _ {2} + k _ {3}}$ ($k = k _ {1} + k _ {2} + k _ {3}$), this statistic specializes `Definition (13.22 GMM subset overidentification statistic)` to maintained instruments $Z _ {a} = (Z _ {1}^{\prime}, Z _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1} + \ell _ {2}}$ ($\ell _ {a} = k _ {1} + \ell _ {2}$, with $\ell _ {2} \ge k _ {2} + k _ {3}$) and tested instruments $Z _ {b} = Y _ {2} \in ℝ^{k _ {2}}$ ($\ell _ {b} = k _ {2}$), forming augmented instruments $Z _ {\mathrm{full}} = (Z _ {1}^{\prime}, Z _ {2}^{\prime}, Y _ {2}^{\prime})^{\prime} \in ℝ^{k _ {1} + \ell _ {2} + k _ {2}}$ while keeping $Y _ {3}$ instrumented rather than included in $Z _ {\mathrm{full}}$. When $\ell _ {2} = k _ {2} + k _ {3}$, $\ell _ {a} = k$ gives $\widetilde{J} = 0$ w.p.a. 1 so $C = \widehat{J}$; when $\ell _ {2} \gt k _ {2} + k _ {3}$, computing $\widetilde{J}$ with the submatrix $(\widehat{\Omega} _ {\mathrm{full}, aa})^{-1}$ guarantees $C \ge 0$ in finite samples.

**Note.** Section 13.24 Subset Endogeneity Test. Source passage: Ch_13/Ch_13.md, lines 695-697; manuscript p. 431.
