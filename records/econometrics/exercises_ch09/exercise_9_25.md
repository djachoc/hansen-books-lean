[Econometrics: records](../README.md) / [`exercises_ch09`](README.md)

### Exercise 9.25

**Depends on:** Definition (9.9 Wald statistic)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 9.25** The data set `Invest1993` on the textbook website contains data on 1962 U.S. firms extracted from Compustat, assembled by Bronwyn Hall, and used in Hall and Hall (1993).

The variables we use in this exercise are in the table below. The flow variables are annual sums. The stock variables are beginning of year.

| &nbsp; | year | year of the observation |
| :--- | :--- | :--- |
| $I$ | inva | Investment to Capital Ratio |
| $Q$ | vala | Total Market Value to Asset Ratio (Tobin's Q) |
| $C$ | cfa | Cash Flow to Asset Ratio |
| $D$ | debta | Long Term Debt to Asset Ratio |

(a) Extract the sub-sample of observations for 1987. There should be 1028 observations. Estimate a linear regression of $I$ (investment to capital ratio) on the other variables. Calculate appropriate standard errors.

(b) Calculate asymptotic confidence intervals for the coefficients.

(c) This regression is related to Tobin's $q$ theory of investment, which suggests that investment should be predicted solely by $Q$ (Tobin's Q). This theory predicts that the coefficient on $Q$ should be positive and the others should be zero. Test the joint hypothesis that the coefficients on cash flow $(C)$ and debt $(D)$ are zero. Test the hypothesis that the coefficient on $Q$ is zero. Are the results consistent with the predictions of the theory?

(d) Now try a nonlinear (quadratic) specification. Regress $I$ on $Q, C, D, Q^{2}, C^{2}, D^{2}, Q \times C, Q \times D, C \times D$. Test the joint hypothesis that the six interaction and quadratic coefficients are zero.

**Note (addendum).** Mathematical completion (problem hypotheses): Include an intercept in both specifications and assume the cross-sectional firm sample satisfies `Assumption 7.2` and `Assumption 7.4` for both the ${4}$-regressor linear model in parts (a)–(c) and the ${10}$-regressor quadratic model in part (d) (the latter requiring finite eighth moments of $(Q, C, D)$ and nonsingular ${10 \times 10}$ second-moment matrix).

**Note.** Section 9.24 Exercises. Source passage: Ch_09/Ch_09.md, lines 1265-1282; manuscript p. 254-255.

**Note (references).** (1) Hall, Bronwyn H. and Robert E. Hall (1993): “The Value and Performance of U.S. Corporations,” *Brookings Papers on Economic Activity*, 1-49. · [DOI 10.2307/2534602](https://doi.org/10.2307/2534602)
