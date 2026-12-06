[Probability and Statistics: records](../README.md) / [`examples_ch17`](README.md)

### Example (17.11 wage kernel comparison)

**Depends on:** Example (17.11 wage bandwidth comparison), Definition (17.3 common normalized kernels), Procedure (17.10 Sheather-Jones bandwidth)

**Statement.**
We can also assess the impact of the choice of kernel function. In Figure 17.6 we display the density estimates calculated using the rectangular, Gaussian, and Epanechnikov kernel functions, and the Sheather-Jones bandwidth (optimized for the Gaussian kernel). The shapes of the three density estimates are very similar, and the Gaussian and Epanechnikov estimates are nearly indistinguishable, with the Gaussian slightly smoother. The estimate using the rectangular kernel, however, is noticably different. It is erratic and non-smooth. This illustrates how the rectangular kernel is a poor choice for density estimation, and the differences between the Gaussian and Epanechnikov kernels are typically minor.

*[Figure 17.6: image not reproduced; see manuscript p. 350.]*
Figure 17.6: Choice of Kernel

**Note (addendum).** Mathematical completion: Holding the Gaussian-optimized Sheather–Jones bandwidth $h = 2.14$ fixed across the Rectangular, Gaussian, and Epanechnikov kernels in Figure 17.6 is mathematically valid *only* because all three kernels in `Definition (17.3 common normalized kernels)` are normalized to unit variance ($\mu _ 2(K) = 1$, `Definition 17.2`): under (17.11), the kernel-dependent factor $R _ K^{1/5}$ equals $(2\sqrt{3})^{-1/5} \approx 0.7800$ (Rectangular), $(2\sqrt{\pi})^{-1/5} \approx 0.7764$ (Gaussian), and $(3\sqrt{5}/25)^{1/5} \approx 0.7687$ (Epanechnikov), differing by less than $1.5{\char"25}$ across all three kernels (whereas on the $[-1, 1]$ unnormalized scale of `Example (Section 17.13 Computation)`, holding $h$ fixed would mis-scale the smoothing windows by $\sqrt{3} \approx 1.732$ and $\sqrt{5} \approx 2.236$). The erratic jaggedness of the Rectangular curve is a regularity phenomenon rather than an AIMSE phenomenon: because $K _ {\mathrm{Rect}}(u) = (2\sqrt{3})^{-1}\mathbb{1}\lbrace\vert u\vert \lt \sqrt{3}\rbrace$ has jump discontinuities at $u = \pm\sqrt{3}$, $\widehat{f} _ {\mathrm{Rect}}(x)$ is a pure step function with up to ${2}n = 2298$ jump discontinuities of height $(2\sqrt{3}\thinspace nh)^{-1} \approx 0.000117$ at $x = X _ i \pm \sqrt{3}h$.

**Note.** The comparison uses the previous wage sample and holds its Gaussian-optimized Sheather-Jones bandwidth fixed. Section 17.11 Recommendations for Bandwidth Selection. Source passage: Ch_17/Ch_17.md, lines 530-533; manuscript p. 349-350.
