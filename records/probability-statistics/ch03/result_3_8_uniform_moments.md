[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.8 uniform moments)

**Depends on:** Definition (3.8 uniform distribution)

**Regime.** One $U[a,b]$ variable.

**Delivers.** Mean and variance.

**Statement.**

$$
    \begin{gathered}
    𝔼[X]=\frac{b+a}{2} \cr
    \mathop{\mathrm{var}}\nolimits[X]=\frac{(b-a)^{2}}{12} .
    \end{gathered}
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of uniform moments and MGF): Assuming $-\infty \lt a \lt b \lt \infty$, compact support $[a, b]$ ensures that all moments and the MGF are finite. Integrating directly gives $𝔼[X^{k}] = \frac{1}{b-a}\int _ {a}^{b} x^{k}\thinspace dx = \frac{b^{k+1} - a^{k+1}}{(k+1)(b-a)}$ for every integer $k \ge 0$; at $k = 1$, $𝔼[X] = \frac{b^{2} - a^{2}}{2(b-a)} = \frac{b+a}{2}$. Setting $\mu = (a+b)/2$ and $u = x - \mu \in [-(b-a)/2, (b-a)/2]$, odd central moments vanish and even central moments equal $𝔼[(X - \mu)^{2m}] = \frac{1}{b-a}\int _ {-(b-a)/2}^{(b-a)/2} u^{2m}\thinspace du = \frac{(b-a)^{2m}}{(2m+1)2^{2m}}$, yielding $\mathop{\mathrm{var}}\nolimits[X] = \frac{(b-a)^{2}}{12}$ at $m = 1$ (and kurtosis ${9}/5$, excess kurtosis $-6/5$, at $m = 2$). By Definition 2.21, for all $t \in ℝ$, $M _ {X}(t) = \frac{e^{tb} - e^{ta}}{t(b-a)}$ for $t \ne 0$ and $M _ {X}(0) = 1$.

**Note.** Section 3.8 Uniform Distribution. Source passage: Ch_03/Ch_03.md, lines 185-190; manuscript p. 59.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/ContinuousBasic.lean#L25-L65)
