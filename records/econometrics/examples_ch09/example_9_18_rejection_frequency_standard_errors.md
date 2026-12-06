[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.18 rejection frequency standard errors)

**Depends on:** Result (9.18 precision of simulated rejection probabilities)

**Statement.**
For example, if we are assessing an asymptotic 5\% test, then we can set $s(\widehat{p})=\sqrt{(.05)(.95) / B} \simeq .22 / \sqrt{B}$. Hence, standard errors for $B=100,1000$, and 5000, are, respectively, $s(\widehat{p})=.022, .007$, and .003.

**Note (addendum).** Mathematical completion: Numerically, $\sqrt{(0.05)(0.95)} = \sqrt{0.0475} \approx 0.217945 \simeq 0.22$, giving exact standard errors $s(\widehat{p}) \approx 0.02179$ ($B = 100$), ${0.006892}$ ($B = 1000$), and ${0.003082}$ ($B = 5000$), which round to ${0.022}$, ${0.007}$, and ${0.003}$.

**Note.** Section 9.18 Monte Carlo Simulation. Source passage: Ch_09/Ch_09.md, lines 800-800; manuscript p. 242.
