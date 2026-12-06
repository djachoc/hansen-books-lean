[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Theorem 3.2

**Depends on:** Definition (3.16 chi-square distribution), Theorem A.28, Definition 2.21

**Regime.** One $\chi^2 _ r$ variable with $r\gt0$.

**Delivers.** Closed form for the chi-square moment generating function.

**Statement.**
**Theorem 3.2** The moment generating function of $Q \sim \chi _ {r}^{2}$ is $M(t)=(1-2 t)^{-r / 2}$.

**Referenced equations:**

$$
    \begin{aligned}
    f(x \mid r) & =\frac{1}{2^{r / 2} \Gamma(r / 2)} x^{r / 2-1} \exp (-x / 2), \quad x \geq 0 \qquad (3.2)\cr
    r & \gt0,
    \end{aligned}
$$

**Proof.**
The MGF of the density (3.2) is

$$
    \begin{aligned}
    \int _ {0}^{\infty} \exp (t q) f(q) d q & =\int _ {0}^{\infty} \exp (t q) \frac{1}{\Gamma\left(\frac{r}{2}\right) 2^{r / 2}} q^{r / 2-1} \exp (-q / 2) d q \cr
    & =\int _ {0}^{\infty} \frac{1}{\Gamma\left(\frac{r}{2}\right) 2^{r / 2}} q^{r / 2-1} \exp (-q(1 / 2-t)) d q \cr
    & =\frac{1}{\Gamma\left(\frac{r}{2}\right) 2^{r / 2}}(1 / 2-t)^{-r / 2} \Gamma\left(\frac{r}{2}\right) \cr
    & =(1-2 t)^{-r / 2}, \qquad (3.6)
    \end{aligned}
$$

the third equality using Theorem A.28.3.

**Note (addendum).** Mathematical completion: The theorem statement omits the essential domain restriction $t \lt 1/2$ (along with $r \gt 0$). In the third equality of the proof, part 3 of Theorem A.28 ($\int _ {0}^{\infty} q^{x-1}e^{-\beta q}\thinspace dq = \beta^{-x}\Gamma(x)$, correcting the misprinted exponent $\beta^{-\alpha}$ in Theorem A.28) requires a strictly positive rate $\beta = 1/2 - t \gt 0$, i.e., $t \lt 1/2$. When $t \ge 1/2$, $\exp(-q(1/2 - t)) = \exp(q(t - 1/2)) \ge 1$ for all $q \gt 0$, so $𝔼[e^{tQ}] \ge \frac{1}{2^{r/2}\Gamma(r/2)}\int _ {1}^{\infty} q^{r/2-1}\thinspace dq = +\infty$ for every $r \gt 0$ (moreover, for $t \gt 1/2$ and $r = 1$, $(1 - 2t)^{-1/2}$ is not even real-valued, whereas the characteristic function $C _ {Q}(t) = (1 - 2i t)^{-r/2}$ in Definition 2.22 exists for all $t \in ℝ$). On $t \lt 1/2$, Theorem 3.2 and `Result (2.23 MGF characterizes the distribution)` immediately imply additive closure: for independent $Q _ {1} \sim \chi _ {r _ {1}}^{2}$ and $Q _ {2} \sim \chi _ {r _ {2}}^{2}$, $M _ {Q _ {1}+Q _ {2}}(t) = (1 - 2t)^{-(r _ {1}+r _ {2})/2}$, so $Q _ {1} + Q _ {2} \sim \chi _ {r _ {1}+r _ {2}}^{2}$.

**Note.** The formula holds for $t\lt1/2$, where the integral in the proof converges. Section 3.16 Chi-Square Distribution. Source passage: Ch_03/Ch_03.md, lines 394-394; proof lines 698-709; manuscript p. 63.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L70-L85). Also: [`theorem_3_2_not_integrable`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L95-L131), [`theorem_3_2_hasLaw`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L87-L93)
