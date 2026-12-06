[Probability and Statistics: records](../README.md) / [`examples_ch08`](README.md)

### Example (8.3 chi-square sample mean)

**Depends on:** Definition (8.3 centered and scaled sample mean)

**Statement.**
A case where we can calculate the exact distribution of $Z _ {n}$ is when $X \sim \chi _ {1}^{2}$. In this case the sum $\sum _ {i=1}^{n} X _ {i}$ has an exact chi-square distribution. The distribution of $Z _ {n}$ takes the known form $\sqrt{n}\left(\chi _ {n}^{2} / n-1\right)$. We display this distribution function in Figure 8.1 for $n=3,10$, and 100. We also display the N(0,2), which has the same mean and variance. We see that the distribution of $Z _ {n}$ is very different from the normal for small $n$, but as $n$ increases the distribution approaches the N(0,2) distribution. For $n=100$ it appears to be quite close. This plot provide the intriguing suggestion that the asymptotic distribution of $Z _ {n}$ is normal. In the following sections we provide further evidence.

*[Figure 8.1: image not reproduced; see manuscript p. 167.]*

Figure 8.1: Convergence of Sample Mean with Chi-Square Variables

**Note (addendum).** Mathematical completion: Assume $X _ 1, \dots, X _ n$ are i.i.d. $\chi _ 1^2$ random variables ($X _ i \stackrel{d}{=} W _ i^2$ with $W _ i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{N}(0, 1){}$), so $\mu = 𝔼[W _ 1^2] = 1$ (`Theorem 5.5`), $\sigma^2 = 𝔼[W _ 1^4] - 1^2 = 3 - 1 = 2$ (`Theorem 5.6`), and $\sum _ {i=1}^n X _ i \stackrel{d}{=} \sum _ {i=1}^n W _ i^2 \sim \chi _ n^2$. Analytically, for any fixed $t \in ℝ$ and $n \gt 4t^2$ (so $\vert2t/\sqrt{n}\vert \lt 1$), the MGF of $Z _ n = \sqrt{n}(\chi _ n^2/n - 1)$ is $M _ n(t) = e^{-t\sqrt{n}}(1 - 2t/\sqrt{n})^{-n/2} = \exp\left(-t\sqrt{n} - \frac{n}{2}\log(1 - \frac{2t}{\sqrt{n}})\right) = \exp(t^2 + O(n^{-1/2})) \to \exp(t^2)$, the MGF of $\mathrm{N}(0, 2)$ (`Theorem 5.3`), confirming $Z _ n \xrightarrow{d} \mathrm{N}(0, 2)$ by `Theorem 8.1`.

**Note.** Figure 8.1 appears on folio 167. Its caption follows the illustration here. Section 8.3 Sample Mean. Source passage: Ch_08/Ch_08.md, lines 35-35, 65-67; manuscript p. 166-167.
