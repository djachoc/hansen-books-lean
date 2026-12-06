[Econometrics: records](../README.md) / [`exercises_ch20`](README.md)

### Exercise 20.16

**Depends on:** Definition (20.5 spline regression model and sieve basis), Definition (20.19 clustered series regression and CR1 CR3 variance estimators), Definition (20.20 pointwise confidence interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 20.16** Take the DDK2011 dataset (full sample). Use a quadratic spline to estimate the regression of testscore on percentile.

(a) Estimate five models: (1) no knots (a quadratic); (2) one knot at 50; (3) two knots at 33 and 66; (4) three knots at 25, 50 \& 75; (5) knots at 20, 40, 60, \& 80. Plot the five estimates. Intrepret your findings.
(b) Select a model. Consider using leave-cluster-one CV.
(c) For your selected specification plot the estimated regression function along with 95\% pointwise confidence intervals. [Use cluster-robust standard errors.] Intrepret your findings.

**Note (addendum).** Mathematical completion (problem hypotheses): Cluster at the school level (`schoolid`, $g = 1, \dots, G$); well-posedness of leave-one-cluster-out cross-validation $\mathop{\mathrm{CV}}\nolimits _ {\text{cl}}(K) = \sum _ {g=1}^{G}\tilde{𝒆} _ {Kg}^{\prime}\tilde{𝒆} _ {Kg}$ and CR3 variance estimation (`Definition (20.19 clustered series regression and CR1 CR3 variance estimators)`) requires $\det(𝑰 _ {n _ {g}} - 𝑯 _ {Kgg}) \ne 0$—equivalently $\mathop{\mathrm{rank}}\nolimits(𝑿 _ {K}^{\prime}𝑿 _ {K} - 𝑿 _ {Kg}^{\prime}𝑿 _ {Kg}) = K$—for every school $g$ across all five models ($K \in \lbrace3, 4, 5, 6, 7\rbrace$), and specify whether CR1 or CR3 from Section 20.19 is used for the $95{\char"25}$ pointwise intervals in part (c).

**Note.** Section 20.32 Exercises. Source passage: Ch_20/Ch_20.md, lines 1495-1499; manuscript p. 745.
