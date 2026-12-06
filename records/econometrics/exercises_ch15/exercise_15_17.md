[Econometrics: records](../README.md) / [`exercises_ch15`](README.md)

### Exercise 15.17

**Depends on:** Example (15.23 monetary policy and aggregate supply shock identification), Definition (15.25 structural VAR with short-run restrictions and structural IRF), Procedure (15.26 sequential IV check for SVAR identification)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.17** Take the quarterly series *gpdic1* (Real Gross Private Domestic Investment), *gdpctpi* (GDP price deflator), *gdpc1* (real GDP), and *fedfunds* (Fed funds interest rate) from `FRED-QD`. Transform the first three into logs, e.g. *gdp* $=100 \log ($*gdpc1*$)$. Consider a structural VAR based on short-run restrictions. Use a structure of the form $𝑨 e _ {t}=\varepsilon _ {t}$. Impose the restrictions that the first three variables do not react to the fed funds rate, that investment does not respond to prices, and that prices do not respond to investment. Finally, impose that investment is short-run unit elastic with respect to GDP (in the equation for investment, the $𝑨$ coefficient on GDP is -1).

(a) Write down the matrix $𝑨$ similar to (15.22), imposing the identifying constraints as defined above.
(b) Is the model identified? Is there a condition for identification? Explain.
(c) In this model are output and price simultaneous, or recursive as in the example described in Section 15.23?
(d) Estimate the structural VAR using 6 lags or a different number of your choosing (justify your choice) and include an exogenous time trend. Report your estimates of the $𝑨$ matrix. Can you interpret the coefficients?
(e) Estimate and report the following three impulse response functions:
    1. The effect of the fed funds rate on GDP.
    2. The effect of the GDP shock on GDP.
    3. The effect of the GDP shock on prices.

**Referenced equations:**

$$
    𝑨 e _ {t}=\varepsilon _ {t} \qquad (15.17)
$$

$$
    𝑨 e _ {t}=𝑩 \varepsilon _ {t} \qquad (15.21)
$$

$$
    𝑨=\left[\begin{array}{ccc}
    1 & a _ {12} & a _ {13} \cr
    a _ {21} & 1 & a _ {23} \cr
    a _ {31} & a _ {32} & 1
    \end{array}\right], \quad 𝑩=\left[\begin{array}{lll}
    b _ {11} & b _ {12} & b _ {13} \cr
    b _ {21} & b _ {22} & b _ {23} \cr
    b _ {31} & b _ {32} & b _ {33}
    \end{array}\right] . \qquad (15.22)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the reduced-form error covariance satisfies $\Sigma = 𝔼[e _ t e _ t^{\prime}] \gt 0$, the structural shocks $\varepsilon _ t$ in $𝑨e _ t = \varepsilon _ t$ are mutually uncorrelated with strictly positive variances $\Sigma _ {\varepsilon} = \mathop{\mathrm{diag}}\nolimits(\sigma _ 1^2, \sigma _ 2^2, \sigma _ 3^2, \sigma _ 4^2) \gt 0$ (following `Procedure (15.26 sequential IV check for SVAR identification)` where diagonal scale is absorbed into $\Sigma _ {\varepsilon}$), and $\det 𝑨 \ne 0$.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1335-1344; manuscript p. 547.
