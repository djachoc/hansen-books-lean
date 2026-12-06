[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.18

**Depends on:** Definition A.10, Definition A.11, Definition A.17

**Regime.** deterministic; elementary real functions on their domains

**Delivers.** indefinite antiderivative formulas for power, exponential, reciprocal, and logarithmic functions

**Statement.**
**Theorem A.18** **Common Integrals**

1. $\int x^{a} d x=\frac{1}{a+1} x^{a+1}+C$
2. $\int e^{x} d x=e^{x}+C$
3. $\int \frac{1}{x} d x=\log \vert x\vert+C$
4. $\int \log x=x \log x-x+C$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.18): Each indefinite-integral formula $\int h(x)\thinspace dx = H(x) + C$ asserts that on any *connected* open interval $I$ in the domain of $h$, $H^{\prime}(x) = h(x)$ on $I$ and every antiderivative $\widetilde{H}$ on $I$ equals $H(x) + C$ for some constant $C \in ℝ$ (since $(\widetilde{H} - H)^{\prime} = 0$ on $I$ implies $(\widetilde{H} - H)(x) = (\widetilde{H} - H)(x _ {0})$ by `Theorem A.14`). Exact domain restrictions and verifications via `Theorem A.13`: (1) requires $a \ne -1$ (omitted in the printed statement; at $a = -1$, $a + 1 = 0$ and item 3 applies instead) on $(0, \infty)$ for general real $a \ne -1$ (on all of $ℝ$ for $a \in ℤ _ {\ge 0}$, and on $(-\infty, 0)$ or $(0, \infty)$ separately for integers $a \le -2$), verified by $\frac{d}{dx}(\frac{1}{a+1}x^{a+1} + C) = \frac{a+1}{a+1}x^{a} = x^{a}$; (2) holds on $ℝ$ since $\frac{d}{dx}(e^{x} + C) = e^{x}$; (3) holds separately on $(-\infty, 0)$ and on $(0, \infty)$ (on the disconnected union $ℝ \setminus \lbrace0\rbrace$ the constants $C _ {-}$ and $C _ {+}$ on the two half-lines may differ), verified by $\frac{d}{dx}\log(x) = 1/x$ for $x \gt 0$ and $\frac{d}{dx}\log(-x) = (-1)/(-x) = 1/x$ for $x \lt 0$ via `Theorem A.9`; (4) (reading $\int \log x\thinspace dx$ with differential $d x$) holds on $(0, \infty)$, verified by the product rule (`Theorem A.10`) $\frac{d}{dx}(x\log x - x + C) = 1 \cdot \log x + x(1/x) - 1 = \log x$.

**Note.** Section A.8 Integration. Source passage: Appendix_A/Appendix_A.md, lines 249-254; manuscript p. 377.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L80-L92). Also: [`theorem_A_18_part1`](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L47-L57), [`theorem_A_18_part4`](../../../lean/Hansen_PSE/AppA/IntegrationAndGamma.lean#L72-L78)
