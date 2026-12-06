[Probability and Statistics: records](../README.md) / [`ch05`](README.md)

### Result (5.4 standard normal cumulants)

**Depends on:** Definition 5.1, Theorem 5.3

**Regime.** Standard normal variable with cumulants defined from the logarithm of its MGF. No additional moment condition is stated.

**Delivers.** Unit second cumulant and vanishing cumulants of every other order.

**Statement.**
We thus find that the cumulants of the standard normal distribution are

$$
    \begin{aligned}
    & \kappa _ {2}=1 \cr
    & \kappa _ {j}=0, \quad j \neq 2 .
    \end{aligned}
$$

Thus the normal distribution has the special property that all cumulants except the second are zero.

**Proof.**
Recall that the cumulants are polynomial functions of the moments and can be found by a power series expansion of the cumulant generating function, the latter the natural log of the MGF. Since the MGF of $Z \sim \mathrm{\nobreakspace N}(0,1)$ is $M(t)=\exp \left(t^{2} / 2\right)$ the cumulant generating function is $K(t)=t^{2} / 2$ which has no further power series expansion.

**Note (addendum).** Mathematical completion: Under `Definition (2.24 cumulants)`, cumulants $\kappa _ {j} = K^{(j)}(0)$ are indexed over integers $j \ge 1$ (with $K(0) = \log M(0) = 0$); since $M(t) = \exp(t^{2}/2) \gt 0$ for all $t \in ℝ$ (`Theorem 5.3` at $\mu = 0, \sigma = 1$), $K(t) = \log M(t) = t^{2}/2$ is an exact quadratic monomial on $ℝ$, so $\kappa _ {1} = K'(0) = 0$, $\kappa _ {2} = K''(0) = 1$, and $\kappa _ {j} = K^{(j)}(0) = 0$ for all integers $j \ge 3$. Note that the closing sentence ('all cumulants except the second are zero') requires $\mu = 0$: for a general $X \sim \mathrm{N}(\mu, \sigma^{2})$ (${\sigma \ge 0}$), $K _ {X}(t) = \mu t + \frac{1}{2}\sigma^{2}t^{2}$ gives $\kappa _ {1} = \mu$, $\kappa _ {2} = \sigma^{2}$, and $\kappa _ {j} = 0$ for all $j \ge 3$ (the vanishing of higher cumulants $j \ge 3$ underlies the normal baseline of the Edgeworth expansion in `Definition (9.8 Edgeworth expansion)` and Bobkov, Chistyakov, and Götze (2023, Proposition 4.7.1), and by Marcinkiewicz (1939) normal laws are the only probability distributions on $ℝ$ whose cumulant generating function is a polynomial).

**Note.** The preceding sentences expand the logarithm of the standard normal MGF. Section 5.4 Normal Cumulants. Source passage: Ch_05/Ch_05.md, lines 75-84; proof lines 74-74; manuscript p. 114.

**Note (references).** (1) Bobkov, S.G., Chistyakov, G.P. and Götze, F. (2023). "Concentration and Gaussian Approximation for Randomized Sums." Probability Theory and Stochastic Modelling 104. Springer. · [DOI 10.1007/978-3-031-31149-9](https://doi.org/10.1007/978-3-031-31149-9) (2) Marcinkiewicz, Józef (1939): “Sur une propriété de la loi de Gauss,” *Mathematische Zeitschrift*, 44, 612-618. · [DOI 10.1007/bf01210677](https://doi.org/10.1007/bf01210677)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch05/UnivariateNormalAndMills.lean#L292-L328)
