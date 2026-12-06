[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.3 normal critical value)

**Depends on:** Definition (9.3 significance level and asymptotic critical value), Definition (9.2 absolute t-statistic)

**Statement.**
For example, since $2(1-\Phi(1.96))=0.05$ it follows that the 5\% asymptotic critical value for the absolute t-statistic is $c=1.96$. Calculation of normal critical values is done numerically in statistical software. For example, in MATLAB the command is `norminv(1-α/2)`.

**Note (addendum).** Mathematical completion: Solving $2(1 - \Phi(c)) = 0.05 \iff \Phi(c) = 0.975$ via the strictly increasing bijection $\Phi : ℝ \to (0, 1)$ gives the exact critical value $c = \Phi^{-1}(0.975) \approx 1.95996398$, whereas at the rounded ${1.96}$ we have $2(1 - \Phi(1.96)) \approx 0.04999579 \simeq 0.05$.

**Note.** Section 9.3 Type I Error. Source passage: Ch_09/Ch_09.md, lines 112-112; manuscript p. 224.
