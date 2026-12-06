[Econometrics: records](../README.md) / [`exercises_ch20`](README.md)

### Exercise 20.17

**Depends on:** Definition (20.2 polynomial regression model), Example (Section 20.6 Illustrating Spline Regression), Definition (20.17 cross-validation criterion), Definition (20.20 pointwise confidence interval), Definition (20.22 partially linear series model)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.17** The CHJ2004 dataset is from Cox, Hansen and Jimenez (2004). As described in Section 20.6 it contains a sample of 8684 urban Phillipino households. This paper studied the crowding-out impact of a family's income on non-governmental transfers. Estimate an analog of Figure 20.2(b) using polynomial regression. Regress transfers on a high-order polynomial in income, and possibly a set of regression controls. Ideally, select the polynomial order by cross-validation. You will need to rescale the variable income before taking polynomial powers. Plot the estimated function along with 95\% pointwise confidence intervals. Comment on the similarities and differences with Figure 20.2(b). For the regression controls consider the following options: (a) Include no additional controls; (b) Follow the original paper and Figure 20.2(b) by including the variables 12-26 listed in the data description file; (c) Make a different selection, possibly based on cross-validation.

**Note (addendum).** Mathematical completion (problem hypotheses): In the partially linear specifications (b) and (c) (`Definition (20.22 partially linear series model)`), $Y _ {i} = X _ {2K}(\text{income} _ {i})^{\prime}\beta _ {2K} + Z _ {i}^{\prime}\beta _ {1} + e _ {K,i}$ (with intercept included in $X _ {2K}$ and excluded from the non-collinear control vector $Z _ {i}$, and $\mathop{\mathrm{rank}}\nolimits([𝑿 _ {2K}, 𝒁] _ {(-i)}) = K + \dim(Z)$ for all $i$), plotting the 1D regression function of `income` and its $95{\char"25}$ HC3 pointwise confidence intervals requires fixing a reference conditioning value $z _ {0}$ for the controls (such as the sample mean $z _ {0} = \bar{Z}$, matching Figure 20.2(b)), because both the plotted level $\widehat{m} _ {K}(x; z _ {0}) = X _ {2K}(x)^{\prime}\widehat{\beta} _ {2K} + z _ {0}^{\prime}\widehat{\beta} _ {1}$ and its standard error $\bigl((X _ {2K}(x)^{\prime}, z _ {0}^{\prime})\widehat{𝑽} _ {\text{HC3}}(X _ {2K}(x)^{\prime}, z _ {0}^{\prime})^{\prime}\bigr)^{1/2}$ depend on $z _ {0}$.

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1501-1501; manuscript p. 745.

**Note (references).** (1) Cox, Donald, Bruce E. Hansen, and Emmanuel Jimenez (2004): “How responsive are private transfers to income? Evidence from a laissez-faire economy,” *Journal of Public Economics*, 88, 2193-2219. · [DOI 10.1016/s0047-2727(03)00069-0](https://doi.org/10.1016/s0047-2727%2803%2900069-0)
