[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Result (9.9 normal approximation errors for t-ratios)

**Depends on:** Theorem 9.12, Definition (9.8 even and odd functions)

**Regime.** Studentized statistic with the second-order expansion and parity of the correction polynomials in Theorem 9.12.

**Delivers.** Normal approximation error of order n to the power −1/2 for T and order n to the power −1 for its absolute value.

**Statement.**
Theorem 9.12 is an Edgeworth expansion for a standard t-ratio.
One implication is that when the normal distribution $\Phi(x)$ is used as an approximation to the actual distribution $ℙ[T \leq x]$, the error is

$$
    ℙ[T \leq x]-\Phi(x)=n^{-1 / 2} p _ {1}(x) \phi(x)+O\left(n^{-1}\right)=O\left(n^{-1 / 2}\right) .
$$

Thus when the normal distribution $2 \Phi(x)-1$ is used as an approximation to the actual distribution $ℙ[\vert T\vert \leq x]$, the error is

$$
    ℙ[\vert T\vert \leq x]-(2 \Phi(x)-1)=n^{-1} 2 p _ {2}(x) \phi(x)+o\left(n^{-1}\right)=O\left(n^{-1}\right) .
$$

**Proof.**
Sometimes we are interested in the distribution of the absolute value of the t-ratio $\vert T\vert$. It has the distribution

$$
    ℙ[\vert T\vert \leq x]=ℙ[-x \leq T \leq x]=ℙ[T \leq x]-ℙ[T\lt x] .
$$

From Theorem 9.12 we find that this equals

$$
    \begin{aligned}
    & \Phi(x)+n^{-1 / 2} p _ {1}(x) \phi(x)+n^{-1} p _ {2}(x) \phi(x) \cr
    & -\left(\Phi(-x)+n^{-1 / 2} p _ {1}(-x) \phi(-x)+n^{-1} p _ {2}(-x) \phi(-x)\right)+o\left(n^{-1}\right) \cr
    & =2 \Phi(x)-1+n^{-1} 2 p _ {2}(x) \phi(x)+o\left(n^{-1}\right)
    \end{aligned}
$$

where the equality holds since $\Phi(-x)=1-\Phi(x), \phi(-x)=\phi(x), p _ {1}(-x)=p _ {1}(x)$ (since $\phi$ and $p _ {1}$ are even functions) and $p _ {2}(-x)=-p _ {2}(x)$ (since $p _ {2}$ is an odd function).

What is occurring is that the $O\left(n^{-1 / 2}\right)$ skewness term affects the two distributional tails equally and offsetting. One tail has extra probability and the other has too little (relative to the normal approximation) so they offset. On the other hand the $O\left(n^{-1}\right)$ kurtosis term affects the two tails equally with the same sign, so the effect doubles (either both tails have too much probability or both have too little probability relative to the normal).

**Note (printed slip).** The subtracted probability prints $ℙ[T\lt x]$. The interval on the same line requires $ℙ[T\lt-x]$.

**Note (addendum).** Mathematical completion (printed sign typo, $x \ge 0$ guard, jump bound, and parity cancellation): Note first a printed typo on line 363, which writes $ℙ[T \le x] - ℙ[T \lt x]$ instead of $ℙ[T \le x] - ℙ[T \lt -x]$. Two mathematical qualifications complete the two-sided derivation (Hall (1992, Section 2.3); cf. `hansen_2022_econometrics :: Definition (7.12 asymptotically pivotal statistic)`, `hansen_2022_econometrics :: Result (7.19 one-sided and two-sided coverage errors)`, `hansen_2022_econometrics :: Definition (10.20 asymptotic refinement)`, and `hansen_2022_econometrics :: Result (10.20 accuracy of nonstudentized intervals)`): (1) *Domain* $x \ge 0$: Both $ℙ[\vert T\vert \le x] = ℙ[-x \le T \le x]$ and $ℙ[\vert T\vert \le x] - (2\Phi(x) - 1) = 2n^{-1}p _ {2}(x)\phi(x) + o(n^{-1})$ hold only for $x \ge 0$ (for $x \lt 0$, $ℙ[\vert T\vert \le x] = 0$ while $2\Phi(x) - 1 \lt 0$, an $O(1)$ discrepancy). (2) *Strict lower tail* $ℙ[T \lt -x]$ *vs CDF* $G _ {n}(-x) = ℙ[T \le -x]$: Because the $o(n^{-1})$ remainder in Theorem 9.12 holds *uniformly* over $y \in ℝ$ (thanks to Cramér's condition) and $\widehat{G} _ {n}(y) := \Phi(y) + n^{-1/2}p _ {1}(y)\phi(y) + n^{-1}p _ {2}(y)\phi(y)$ is globally Lipschitz on $ℝ$, sandwiching $G _ {n}(-x - n^{-2}) \le ℙ[T \lt -x] \le G _ {n}(-x)$ gives $\sup _ {x \ge 0} \vert ℙ[T \lt -x] - \widehat{G} _ {n}(-x)\vert = o(n^{-1})$ (in particular $\sup _ {y \in ℝ} ℙ[T = y] = o(n^{-1}){}$). Using $\Phi(-x) = 1 - \Phi(x)$ and $\phi(-x) = \phi(x)$ (`Result (5.2 standard normal symmetry)`), $p _ {1}(-x) = p _ {1}(x)$, and $p _ {2}(-x) = -p _ {2}(x)$ then cancels $n^{-1/2}p _ {1}$ and doubles $n^{-1}p _ {2}$ uniformly over $x \in [0, \infty)$ (moreover, when a ${3}$-term Edgeworth expansion holds, $p _ {3}$ is again even so $n^{-3/2}p _ {3}$ also cancels, sharpening the two-sided remainder to $o(n^{-3/2})$, and to $O(n^{-2})$ when the ${3}$-term remainder is itself $O(n^{-2})$ as in Hall (1992, Section 2.3)).

**Note.** The signed-statistic error follows directly by subtraction. The next page compares the two tails and uses the parity of both correction terms. Section 9.9 Edgeworth Expansion for Smooth Function Model. Source passage: Ch_09/Ch_09.md, lines 353-358, 377-381; proof lines 360-376, 383-383; manuscript p. 186-187.

**Note (references).** (1) Hall, Peter (1992): *The Bootstrap and Edgeworth Expansion*, Springer-Verlag. · [DOI 10.1007/978-1-4612-4384-7](https://doi.org/10.1007/978-1-4612-4384-7) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/HermiteAndCornishFisher.lean#L528-L828). Also: [`result_9_9_normal_approximation_errors_t_leading`](../../../lean/Hansen_PSE/Ch09/HermiteAndCornishFisher.lean#L830-L938)
