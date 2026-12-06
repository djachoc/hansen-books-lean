[Probability and Statistics: records](../README.md) / [`examples_ch08`](README.md)

### Example (8.7 U.S. wages)

**Depends on:** Theorem 8.3, Definition (8.7 approximate normal distribution of the sample mean), Example (Section 7.8 Illustrating Chebyshev's)

**Statement.**
**Example**: U.S. wages. Since $\mu=24$ and $\sigma^{2}=430, \bar{X} _ {n} \underset{a}{\sim} \mathrm{\nobreakspace N}(24,0.43)$ if $n=1000$. We can also use the calculation to revisit the question of Section 7.8: how large does $n$ need to be so that $\bar{X} _ {n}$ is within &#8203;\$1 of the true mean? The asymptotic approximation states that if $n=2862$ then $1 / \mathop{\mathrm{sd}}\nolimits\left(\bar{X} _ {n}\right)=\sqrt{2862 / 430}=2.58$. Then

$$
    ℙ\left[\left\vert\bar{X} _ {n}-\mu\right\vert \geq 1\right] \underset{a}{\sim} ℙ[\vert\mathrm{\nobreakspace N}(0,1)\vert \geq 2.58]=0.01
$$

from the normal table. Thus the asymptotic approximation indicates that a sample size of $n=2862$ is sufficient for this degree of accuracy, which is considerably different from the $n=43,000$ obtained by Chebyshev's inequality.

**Note (addendum).** Mathematical completion: Assume an i.i.d. wage sample $X _ 1, \dots, X _ n$ with $\mu = 24$ and $\sigma^2 = 430$. Solving $2(1 - \Phi(\sqrt{n/430})) = 0.01$ with the rounded two-decimal normal quantile $z _ {0.995} \approx 2.58$ gives $n = 430 \times 2.58^2 = 2862.252$ (rounded to ${2862}$, where $\sqrt{2862/430} \approx 2.5799$ and $2(1 - \Phi(\sqrt{2862/430})) \approx 0.00988$), whereas the exact quantile $\Phi^{-1}(0.995) \approx 2.57583$ gives $n = \lceil 430 \times (\Phi^{-1}(0.995))^2 \rceil = \lceil 2853.01 \rceil = 2854$. Unlike the Chebyshev sample size $n = 43{,}000$ in `Example (Section 7.8 Illustrating Chebyshev's)`, which guarantees $ℙ(\vert\bar{X} _ n - \mu\vert \ge 1) \le 0.01$ non-asymptotically for every finite $n \ge 43{,}000$, $n = 2862$ relies on the large-sample CLT limit $\lim _ {n \to \infty}ℙ(\sqrt{n}\vert\bar{X} _ n - \mu\vert/\sigma \ge z) = 2(1 - \Phi(z))$ (`Theorem 8.3`) and can differ by $O(n^{-1/2})$ from exact finite-sample tail probabilities under heavy wage skewness (Davidson (1994, Theorem 25.7); `Theorem 9.11`).

**Note.** Section 8.7 Applying the Central Limit Theorem. Source passage: Ch_08/Ch_08.md, lines 171-177; manuscript p. 169-170.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
