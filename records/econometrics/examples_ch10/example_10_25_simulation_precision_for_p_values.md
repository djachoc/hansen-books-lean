[Econometrics: records](../README.md) / [`examples_ch10`](README.md)

### Example (10.25 simulation precision for p-values)

**Depends on:** Definition (10.21 bootstrap p-value), Procedure (10.25 selecting bootstrap replications)

**Statement.**
A useful way to think about the accuracy of bootstrap methods stems from the calculation of p-values. The bootstrap p-value $p^{\ast}$ is an average of $B$ Bernoulli draws. The variance of the simulation estimator of $p^{\ast}$ is $p^{\ast}\left(1-p^{\ast}\right) / B$, which is bounded above by ${1} / 4 B$. To calculate the p-value within, say, 0.01 of the true value with 95\% probability requires a standard error below 0.005. This is ensured if $B \geq 10,000$.

**Note (addendum).** Mathematical completion: Verifying the exact calculation: conditional on $𝒳 _ n$, $\mathop{\mathrm{sd}}\nolimits^\ast(p _ B^\ast) = \sqrt{p _ \infty^\ast(1 - p _ \infty^\ast)/B} \le \frac{1}{2\sqrt{B}}$ (attained at $p _ \infty^\ast = 1/2$), so $\frac{1}{2\sqrt{B}} \le 0.005 \iff \sqrt{B} \ge 100 \iff B \ge 10{,}000$ (giving $1.96 \mathop{\mathrm{sd}}\nolimits^\ast(p _ B^\ast) \le 0.0098 \lt 0.01$ uniformly over all $p _ \infty^\ast \in [0, 1]$, while near the crucial rejection boundary $p _ \infty^\ast = 0.05$, $\mathop{\mathrm{sd}}\nolimits^\ast(p _ B^\ast) = \sqrt{0.05(0.95)/10{,}000} = 0.00218$, so a $95{\char"25}$ simulation margin of error at $p _ \infty^\ast = 0.05$ is only ${\pm 0.0043}$).

**Note.** Section 10.25 How Many Bootstrap Replications? Source passage: Ch_10/Ch_10.md, lines 1387-1387; manuscript p. 292.
