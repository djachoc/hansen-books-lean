[Econometrics: records](../README.md) / [`exercises_ch13`](README.md)

### Exercise 13.22

**Depends on:** Definition (13.14 GMM Wald statistic), Definition (13.19 GMM distance statistic), Definition (13.21 GMM overidentification statistic), Theorem 13.8, Theorem 13.12, Theorem 13.14

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 13.22** Consider the just-identified model $Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e$ with $𝔼[Z e]=0$ where $X=\left(X _ {1}^{\prime}\nobreakspace X _ {2}^{\prime}\right)^{\prime} \in ℝ^{k}$ and $Z \in ℝ^{k}$. We want to test $ℍ _ {0}: \beta _ {1}=0$. Three econometricians are called for advice.

- Econometrician 1 proposes testing $ℍ _ {0}$ by a Wald statistic.
- Econometrician 2 suggests testing $ℍ _ {0}$ by the GMM Distance Statistic.
- Econometrician 3 suggests testing $ℍ _ {0}$ using the test of overidentifying restrictions.

You are asked to settle this dispute. Explain the advantages and/or disadvantages of the different procedures in this specific context.

**Note (addendum).** Mathematical completion (problem hypotheses): Partition $X _ {i} = (X _ {1i}^{\prime}, X _ {2i}^{\prime})^{\prime}$ with $X _ {1i} \in ℝ^{k _ {1}}$, $X _ {2i} \in ℝ^{k _ {2}}$ ($k _ {1} \ge 1$, $k _ {2} \ge 1$, $k _ {1} + k _ {2} = k$), and assume $(Y _ {i}, X _ {i}, Z _ {i}) _ {i=1}^{n}$ satisfy `Assumption 12.2` (i.i.d., finite fourth moments, $\Omega = 𝔼[Z _ {i}Z _ {i}^{\prime}e _ {i}^{2}] \gt 0$, and nonsingular $k \times k$ cross-moment $\det(𝔼[Z _ {i}X _ {i}^{\prime}]) \ne 0$, which automatically implies $\mathop{\mathrm{rank}}\nolimits(𝔼[Z _ {i}X _ {2i}^{\prime}]) = k _ {2}$ under $ℍ _ {0} : \beta _ {1} = 0$).

**Note.** Section 13.29 Exercises. Source passage: Ch_13/Ch_13.md, lines 1168-1174; manuscript p. 440.
