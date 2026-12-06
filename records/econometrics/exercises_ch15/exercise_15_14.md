[Econometrics: records](../README.md) / [`exercises_ch15`](README.md)

### Exercise 15.14

**Depends on:** Definition (15.5 cumulative and long-run impulse response), Example (Section 15.13 Illustration), Definition (15.19 orthogonalized and cumulative orthogonalized impulse response functions), Definition (15.20 orthogonalized impulse response estimator), Example (Section 15.21 Illustration), Example (15.23 monetary policy and aggregate supply shock identification)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 15.14** Take the quarterly series *gdpc1* (real GDP), *gdpctpi* (GDP price deflator), and *fedfunds* (Fed funds interest rate) from `FRED-QD`. Transform the first two into growth rates as in Section 15.13. Estimate the same three-variable VAR(6) using the same ordering. The identification strategy discussed in Section 15.23 specifies the supply shock as the orthogonalized shock to the GDP equation. Calculate the impulse response function of GDP, the price level, and the Fed funds rate with respect to this supply shock. For the first two this will require calculating the cumulative impulse response function. (Explain why.) Comment on the estimated functions.

**Note (addendum).** Mathematical completion (problem hypotheses): When cumulating the orthogonalized impulse responses of the growth rates $100\Delta\log(\mathit{gdpc1} _ t)$ and $100\Delta\log(\mathit{gdpctpi} _ t)$ with respect to the first (supply) shock to obtain the responses of $100\log(\mathit{gdpc1} _ {t+h})$ and $100\log(\mathit{gdpctpi} _ {t+h})$, include the $\ell = 0$ contemporaneous impact term $\widehat{\mathop{\mathrm{OIRF}}\nolimits}(0) = \widehat{𝑩}$ in the cumulative sum $\sum _ {\ell=0}^h \widehat{\mathop{\mathrm{OIRF}}\nolimits}(\ell)$ (`Definition (15.5 cumulative and long-run impulse response)` printed-slip note).

**Note.** Section 15.32 Exercises. Source passage: Ch_15/Ch_15.md, lines 1324-1324; manuscript p. 546.
