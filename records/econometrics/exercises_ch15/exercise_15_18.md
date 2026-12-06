[Econometrics: records](../README.md) / [`exercises_ch15`](README.md)

### Exercise 15.18

**Depends on:** Example (Section 15.24 Oil Price Shocks), Definition (15.25 structural VAR with short-run restrictions and structural IRF), Procedure (15.26 sequential IV check for SVAR identification)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.18** Take the `Kilian2009` dataset which has the variables *oil* (oil production), *output* (global economic activity), and *price* (price of crude oil). Consider a structural VAR based on short-run restrictions. Use a structure of the form $𝑨 e _ {t}=\varepsilon _ {t}$. Impose the restrictions that oil production does not respond to output or oil prices, and that output does not respond to oil production. The last restriction can be motivated by the observation that supply disruptions take more than a month to reach the retail market so the effect on economic activity is similarly delayed by one month.

(a) Write down the matrix $𝑨$ similar to (15.22) imposing the identifying constraints as defined above.
(b) Is the model identified? Is there a condition for identification? Explain.
(c) Estimate the structural VAR using 4 lags or a different number of your choosing (justify your choice). (As described in that section, multiply "oil" by -1 so that all shocks increase prices.) Report your estimates of the $𝑨$ matrix. Can you interpret the coefficients?
(d) Estimate the impulse response of oil price with respect to the three shocks. Comment on the estimated functions.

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

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\Sigma = 𝔼[e _ t e _ t^{\prime}] \gt 0$, mutually uncorrelated structural shocks $\varepsilon _ t$ in $𝑨e _ t = \varepsilon _ t$ with diagonal positive definite covariance $\Sigma _ {\varepsilon} = \mathop{\mathrm{diag}}\nolimits(\sigma _ 1^2, \sigma _ 2^2, \sigma _ 3^2) \gt 0$ (`Procedure (15.26 sequential IV check for SVAR identification)`), and $\det 𝑨 \ne 0$.

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1346-1351; manuscript p. 547-548.
