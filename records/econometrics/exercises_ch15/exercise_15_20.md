[Econometrics: records](../README.md) / [`exercises_ch15`](README.md)

### Exercise 15.20

**Depends on:** Definition (15.5 cumulative and long-run impulse response), Definition (15.12 Akaike information criterion for VAR lag selection), Definition (15.27 structural VAR with long-run restrictions)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.20** Shapiro and Watson (1988) estimated a structural VAR imposing long-run constraints. Replicate a simplified version of their model. Take the quarterly series *hoanbs* (hours worked, nonfarm business sector), *gdpc1* (real GDP), and *gdpctpi* (GDP deflator) from `FRED-QD`. Transform the first two to growth rates and for the third (GDP deflator) take the second difference of the logarithm (differenced inflation). Shapiro and Watson estimated a structural model imposing the constraints that labor supply hours are long-run unaffected by output and inflation and GDP is long-run unaffected by demand shocks. This implies a recursive ordering in the variables for a long-run restriction.

(a) Write down the matrix $𝑪$ as in (15.24) imposing the identifying constraints as defined above.
(b) Is the model identified?
(c) Use the AIC to select the number of lags for a VAR.
(d) Estimate the structural VAR. Report the estimated $𝑪$ matrix. Can you interpret the coefficients?
(e) Estimate the structural impulse responses of the level of GDP with respect to the three shocks. Interpret the results.

**Referenced equations:**

$$
    𝑪=\left[\begin{array}{cc}
    c _ {11} & 0 \cr
    c _ {21} & c _ {22}
    \end{array}\right] . \qquad (15.24)
$$

$$
    𝑪 𝑪^{\prime}=𝑨(1)^{-1} 𝑩 𝑩^{\prime} 𝑨(1)^{-1 \prime}=𝑨(1)^{-1} \Sigma 𝑨(1)^{-1 \prime} . \qquad (15.25)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the three-variable transformed $\mathop{\mathrm{VAR}}\nolimits(p)$ is causal and covariance stationary with ${\Sigma \gt 0}$ and $\det 𝑨(1) \ne 0$, evaluate $\mathop{\mathrm{AIC}}\nolimits(p)$ in part (c) on a common post-maximum-lag sample, impose positive diagonal sign normalizations $c _ {11}, c _ {22}, c _ {33} \gt 0$ on the ${3 \times 3}$ lower-triangular long-run matrix $𝑪$ (`Definition (15.27 structural VAR with long-run restrictions)`), and include the $\ell = 0$ impact term when cumulating GDP growth responses into log-level GDP responses in part (e).

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1360-1366; manuscript p. 548.

**Note (references).** (1) Shapiro, Matthew D. and Mark W. Watson (1988): “Sources of business cycle fluctuations,” in Stanley Fischer (editor) *NBER Macroeconomics Annual*, 111-148, MIT Press. · [DOI 10.1086/654078](https://doi.org/10.1086/654078)
