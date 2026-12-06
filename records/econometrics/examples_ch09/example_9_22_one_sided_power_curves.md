[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.22 one-sided power curves)

**Depends on:** Definition (9.22 asymptotic local power)

**Statement.**
In Figure 9.3(a) we plot the local power function $\pi(\delta)$ as a function of $\delta \in[-1,4]$ for tests of asymptotic size $\alpha=0.05$ and $\alpha=0.01$. $\delta=0$ corresponds to the null hypothesis so $\pi(\delta)=\alpha$. The power functions are monotonically increasing in $\delta$. Note that the power is lower than $\alpha$ for ${\delta\lt0}$ due to the one-sided nature of the test.

We can see that the power functions are ranked by $\alpha$ so that the test with $\alpha=0.05$ has higher power than the test with $\alpha=0.01$. This is the inherent trade-off between size and power. Decreasing size induces a decrease in power, and conversely.

*[Figure 9.3: image not reproduced; see manuscript p. 248.]*
(a) One-Sided t Test  (b) Vector Case
Figure 9.3: Asymptotic Local Power Function

**Note (printed slip).** In Figure 9.3(a) the lower power curve is labelled α = 0.1; it is the curve for α = 0.01 (the text plots sizes 0.05 and 0.01 and puts 50% power for the 1% test at δ = 2.33), since a test of size 0.1 would have higher power than the 5% test.

**Note (addendum).** Mathematical completion: For any $0 \lt \alpha _ {1} \lt \alpha _ {2} \lt 1$, strict monotonicity of $\Phi^{-1}$ on $(0, 1)$ gives $c(\alpha _ {1}) = \Phi^{-1}(1 - \alpha _ {1}) \gt \Phi^{-1}(1 - \alpha _ {2}) = c(\alpha _ {2})$ (${2.32635 \gt 1.64485}$ for $\alpha _ {1} = 0.01 \lt \alpha _ {2} = 0.05$), so strict monotonicity of $\Phi$ on $ℝ$ implies $\pi _ {\alpha _ {1}}(\delta) = \Phi(\delta - c(\alpha _ {1})) \lt \Phi(\delta - c(\alpha _ {2})) = \pi _ {\alpha _ {2}}(\delta)$ for every $\delta \in ℝ$.

**Note.** Section 9.22 Asymptotic Local Power. Source passage: Ch_09/Ch_09.md, lines 979-985; manuscript p. 247-248.
