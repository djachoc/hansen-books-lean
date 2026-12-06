[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Result (13.15 p-value rejection rule)

**Depends on:** Definition (13.15 p-value), Theorem 13.1

**Regime.** Upper-tail test with null distribution function G₀ and a critical value calibrated to significance level α.

**Delivers.** Equivalence of rejection by the statistic and by its upper-tail p-value.

**Statement.**
Thus the decision "Reject $ℍ _ {0}$ when $T\gt c$" is identical to "Reject $ℍ _ {0}$ when $p\lt\alpha$". Thus a simple reporting rule is: Report $p$. Given $p$, a user can interpret the test using any desired critical value. The p-value $p$ transforms $T$ to an easily interpretable universal scale.

**Proof.**
Since $G _ {0}(x)$ is monotonically increasing, $p$ is a monotonically decreasing function of $T$. Furthermore, $G _ {0}(c)=\alpha$.

**Note (printed slip).** The argument prints G₀(c) = α. The upper-tail probability is 1 − G₀(c) = α.

**Note (addendum).** Mathematical completion: Complementing the printed slip $1 - G _ {0}(c) = \alpha$, pointwise equality of the events $\lbrace T \gt c\rbrace$ and $\lbrace p \lt \alpha\rbrace$ for $c = G _ {0}^{-1}(1 - \alpha)$ and $p = 1 - G _ {0}(T)$ holds if and only if $G _ {0}(c) = 1 - \alpha$ (e.g., $G _ {0}$ **continuous at $c$**; continuity itself is not required, as $\tfrac{1}{2}\delta _ {0} + \tfrac{1}{2}\mathrm{Uniform}(0, 1)$ with $\alpha = \tfrac{1}{2}$ shows) and $G _ {0}$ is **strictly increasing immediately to the right of $c$** ($G _ {0}(t) \gt 1 - \alpha$ for all $t \gt c$), in which case $T \gt c \iff G _ {0}(T) \gt G _ {0}(c) = 1 - \alpha \iff p \lt \alpha$. If $G _ {0}$ (continuous or not) has a flat plateau $G _ {0} \equiv 1 - \alpha$ on $[c, b]$ ($b \gt c$), $\lbrace T \gt c\rbrace$ and $\lbrace p \lt \alpha\rbrace$ differ only on $(c, b]$, which has $F _ {0}$-probability $G _ {0}(b) - G _ {0}(c) = 0$ (so they coincide $F _ {0}$-almost surely). When $G _ {0}$ has discrete jumps, $\lbrace1 - G _ {0}(T) \lt \alpha\rbrace$ can strictly contain $\lbrace T \gt c\rbrace$ and exceed level $\alpha$, whereas rejecting when $p^{\ast}(T) := 1 - G _ {0}(T-) \le \alpha$ always controls size at level $\alpha$ (and coincides identically with $\lbrace T \gt G _ {0}^{-1}(1 - \alpha)\rbrace$ for every pure step-function CDF $G _ {0}$ since $G _ {0}(c-) \lt 1 - \alpha$).

**Note.** The preceding two sentences use monotonicity of the null distribution and its value at the critical threshold. Section 13.15 P-Value. Source passage: Ch_13/Ch_13.md, lines 598-598; proof lines 597-597; manuscript p. 290.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L411-L479). Also: [`result_13_15_p_value_rejection_rule_iff`](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L481-L510), [`result_13_15_p_value_rejection_rule_of_cdf_eq`](../../../lean/Hansen_PSE/Ch13/SizePowerAndExactT.lean#L512-L588)
