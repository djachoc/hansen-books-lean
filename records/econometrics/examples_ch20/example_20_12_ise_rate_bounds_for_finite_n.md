[Econometrics: records](../README.md) / [`examples_ch20`](README.md)

### Example (20.12 ISE rate bounds for finite n)

**Depends on:** Theorem 20.7

**Statement.**
To illustrate, Figure 20.5 displays the ISE rate bounds $K^{-4}+K / n$ as a function of $K$ for $n=10,30,150$. The filled circles mark the ISE-minimizing $K$, which are $K=2,3$, and 4 for the three functions. Notice that the ISE functions are steeply downward sloping for small $K$ and nearly flat for large $K$ (when $n$ is large). This is because the bias term $K^{-4}$ dominates for small values of $K$ while the variance term $K / n$ dominates for large values of $K$ and the latter flattens as $n$ increases.

*[Figure 20.5: image not reproduced; see manuscript p. 722.]*
Figure 20.5: Integrated Squared Error

**Note (addendum).** Mathematical completion: Treating $g _ {n}(K) := K^{-4} + K/n$ (corresponding to $\alpha = 2$ in (20.25) with unit leading constants) on $(0, \infty)$, $g _ {n}^{\prime\prime}(K) = 20K^{-6} \gt 0$ shows $g _ {n}$ is strictly convex with unique continuous minimizer $K^{\ast}(n) = (4n)^{1/5}$ where $g _ {n}^{\prime}(K^{\ast}) = -4(K^{\ast})^{-5} + n^{-1} = 0$. For $n = 10, 30, 150$, $K^{\ast}(n) = (40)^{1/5} \approx 2.091$, $(120)^{1/5} \approx 2.605$, and $(600)^{1/5} \approx 3.594$; because $g _ {n}$ is strictly convex, the unique integer minimizer over $K \in ℤ _ {\ge 1}$ must be either $\lfloor K^{\ast}(n)\rfloor$ or $\lceil K^{\ast}(n)\rceil$, and direct evaluation confirms $g _ {10}(2) = 0.2625 \lt g _ {10}(3) \approx 0.3123$ ($\widehat{K} = 2$), $g _ {30}(3) \approx 0.11235 \lt g _ {30}(2) \approx 0.12917$ ($\widehat{K} = 3$), and $g _ {150}(4) \approx 0.03057 \lt g _ {150}(3) \approx 0.03235$ ($\widehat{K} = 4$), matching all three marked points in Figure 20.5.

**Note.** Plots the bias-variance bound $K^{-4} + K / n$ against $K$ for $n = 10, 30, 150$, showing ISE-minimizing orders $K = 2, 3, 4$. Section 20.12 Convergence Rate. Source passage: Ch_20/Ch_20.md, lines 521-521, 527-528; manuscript p. 721-722.
