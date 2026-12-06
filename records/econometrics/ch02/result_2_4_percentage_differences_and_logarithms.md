[Econometrics: records](../README.md) / [`ch02`](README.md)

### Result (2.4 percentage differences and logarithms)

**Depends on:** Result (2.4 logarithmic approximation)

**Regime.** Deterministic, positive inputs and a small percentage difference.

**Delivers.** Percentage difference approximated by one hundred times the log difference.

**Statement.**
This shows that 100 multiplied by the difference in logarithms is approximately the percentage difference. Numerically, the approximation error is less than 0.1 percentage points for $\vert p\vert \leq 10$.

**Referenced equations:**

$$
    \log (1+x) \simeq x . \qquad (2.3)
$$

**Proof.**
Take two positive numbers $a$ and $b$. The percentage difference between $a$ and $b$ is

$$
    p=100\left(\frac{a-b}{b}\right) .
$$

Rewriting,

$$
    \frac{a}{b}=1+\frac{p}{100} .
$$

Taking natural logarithms,

$$
    \log a-\log b=\log \left(1+\frac{p}{100}\right) . \qquad (2.2)
$$

Applying (2.3) to (2.2) and multiplying by 100 we find

$$
    p \simeq 100(\log a)-\log b) .
$$

**Note (printed slip).** The display that follows “Applying (2.3) to (2.2) and multiplying by 100” is printed as p ≃ 100(log a) − log b), with a stray closing parenthesis after log a. Read p ≃ 100(log a − log b).

**Note (addendum).** The text says the approximation error of p ≃ 100(log a − log b) “is less than 0.1 percentage points for &#124;p&#124; ≤ 10”. That bound does not hold: at p = 10 the exact value is 100 log(1.1) = 9.53, an error of about 0.47 percentage points (0.54 at p = −10). The error stays below 0.1 percentage points only for &#124;p&#124; up to about 4.4.

**Note (addendum).** Mathematical completion: Complementing the printed-slip and numerical-bound notes, well-posedness of (2.2) over $ℝ$ requires $a \gt 0$ and $b \gt 0$, which restricts $p = 100(a - b)/b \in (-100, \infty)$. Writing $\Delta := \log a - \log b \in ℝ$, exponentiating (2.2) yields the exact semi-log conversion formula $p = 100(e^{\Delta} - 1)$ (Halvorsen and Palmquist (1980)), with exact convex remainder $p - 100\Delta = 100(e^{\Delta} - 1 - \Delta) = 100\int _ {0}^{\Delta} (\Delta - t)e^{t}\thinspace dt \ge 0$ strictly positive for every ${\Delta \ne 0}$: thus $100(\log a - \log b)$ always strictly understates $p = 100(a - b)/b$ whether $a \gt b$ (${\Delta \gt 0}$, e.g. $\Delta = 0.24$ gives exact $p = 100(e^{0.24} - 1) \approx 27.12{\char"25} \gt 24{\char"25}$) or $0 \lt a \lt b$ (${\Delta \lt 0}$, e.g. $\Delta = -0.24$ gives exact $p = 100(e^{-0.24} - 1) \approx -21.34{\char"25} \gt -24{\char"25}$), whereas ${100\Delta}$ equals ${100}(a - b)/L(a, b)$ identically relative to the logarithmic mean $L(a, b) := (a - b)/(\log a - \log b) \in (\min(a, b), \max(a, b))$ for $a \ne b$.

**Note.** The preceding paragraphs define the percentage difference and apply the logarithm expansion. Section 2.4 Logs and Percentages. Source passage: Ch_02/Ch_02.md, lines 178-178; proof lines 140-156, 172-176; manuscript p. 17.

**Note (references).** (1) Halvorsen, Robert and Raymond Palmquist (1980): “The interpretation of dummy variables in semilogarithmic equations,” *American Economic Review*, 70, 474-475. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L75-L107). Also: [`result_2_4_percentage_differences_logarithms_printed_bound_false`](../../../lean/Hansen_METRICS/Ch02/LogAndCEF.lean#L667-L685)
