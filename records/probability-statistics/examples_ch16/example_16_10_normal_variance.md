[Probability and Statistics: records](../README.md) / [`examples_ch16`](README.md)

### Example (16.10 Normal Variance)

**Depends on:** Result (16.9 marginal posteriors under normal sampling), Definition 16.2, Example (16.9 normal marginal posteriors), Example (16.10 Normal Mean)

**Statement.**
**Example**: Normal Variance. Consider the same model but now construct a credible interval for $\nu$. Its marginal posterior is $\chi _ {n-1+2 \alpha}^{2} /\left(n \widehat{\sigma} _ {\text {mle }}^{2}+2 \beta\right)$. Since the posterior is asymmetric the credible set will be asymmetric as well.

To illustrate, Figure 16.5 displays the posterior density for the precision from Figure 16.3 with $n=10$. The 95\% Bayes credible interval is marked by the horizontal line leading to the arrows to the x-axis. In contrast to the previous example, this posterior is asymmetric so the credible set is asymmetric about the posterior mean (the latter is marked by the arrow). Also displayed is the MLE and the 95\% classical confidence interval. The latter is marked by the arrows underneath the x-axis. The Bayes interval has shorter length than the classical interval because the former utilizes the information in the prior. However the difference is not large in this example because the prior is relatively diffuse reflecting low prior confidence in knowledge about the precision.

If a confidence interval is desired for a transformation of the precision this transformation can be applied directly to the endpoints of the credible set. In this example the endpoints are $L=0.17$ and $U=0.96$. Thus the $95 {\char"25}$ HPD credible interval for the variance $\sigma^{2}$ is $[1 / .96,1 / .17]=[1.04,5.88]$ and for the standard deviation is $[1 / \sqrt{.96}, 1 / \sqrt{.17}]=[1.02,2.43]$.

*[Figure 16.5: image not reproduced; see manuscript p. 330.]*

Figure 16.5: Credible Set for Normal Precision

**Note (addendum).** The example calls the reciprocal and inverse-square-root transforms of the precision interval HPD intervals. These monotone transformations preserve posterior probability, but the Jacobians in the transformed densities generally destroy equality of the endpoint densities.

**Note (addendum).** Mathematical completion: Explicitly, if $[L, U]$ ($0 \lt L \lt U$) is the $1 - \eta$ HPD interval for precision $\nu$ satisfying $f _ {\nu}(L) = f _ {\nu}(U)$, then under the strictly decreasing bijection $v = \sigma^{2} = \nu^{-1}$ (`Theorem 2.4`), the Inverse-Gamma posterior density of $\sigma^{2}$ is $f _ {\sigma^{2}}(v) = f _ {\nu}(v^{-1})v^{-2}$, so at the inverted endpoints $v _ {L} = 1/U$ and $v _ {U} = 1/L$ we have $f _ {\sigma^{2}}(1/U)/f _ {\sigma^{2}}(1/L) = (U/L)^{2} \approx (0.9639/0.1708)^{2} \approx 31.8 \ne 1$ (and for $\sigma = \nu^{-1/2}$, $f _ {\sigma}(s) = 2f _ {\nu}(s^{-2})s^{-3}$ gives $f _ {\sigma}(1/\sqrt{U})/f _ {\sigma}(1/\sqrt{L}) = (U/L)^{3/2} \approx 13.4 \ne 1$). Thus $[1.04, 5.88]$ (from $1/0.96 \approx 1.042$ and $1/0.17 \approx 5.882$; unrounded $[1.037, 5.855]$, length ${4.82}$) and $[1.02, 2.43]$ are valid $95{\char"25}$ equal-image credible intervals (note "confidence interval" in the third paragraph is used loosely for credible interval), whereas solving `Procedure (16.10 numerical HPD endpoints)` directly on $f _ {\sigma^{2}}$ gives the true $95{\char"25}$ HPD interval $[0.776, 4.145] \approx [0.78, 4.15]$ (strictly shorter length ${3.37}$ under the printed $\mathop{\mathrm{InverseGamma}}\nolimits(6.5, 12)$ posterior, or $[0.818, 4.078]$ of length ${3.26}$ under the exact $\mathop{\mathrm{InverseGamma}}\nolimits(7, 171/13)$ posterior of `Example (16.9 normal marginal posteriors)`).

**Note.** Section 16.10 Credible Sets. Source passage: Ch_16/Ch_16.md, lines 523-531; manuscript p. 329-330.
