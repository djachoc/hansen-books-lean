[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Condition (17.16 bounded kernel support)

**Depends on:** Definition 17.1

**Regime.** The formal arguments use kernels vanishing outside a fixed bounded interval. The author states that the Gaussian case requires a more detailed argument.

**Statement.**
For simplicity all formal results assume that the kernel $K(u)$ has bounded support, that is, for some $a\lt\infty, K(u)=0$ for $\vert u\vert\gt a$. This includes most kernels used in applications with the exception of the Gaussian kernel. The results apply as well to the Gaussian kernel but with a more detailed argument.

**Note (addendum).** Mathematical completion: Across Section 17.16, bounded support $K(u) = 0$ for $\vert u\vert \gt a$ is used only to localize $x + hu \in 𝒩$ in the bias and variance expansions (17.4), (17.5), and (17.7)—the Lindeberg step in `Theorem 17.7` uses only $0 \le K(u) \le \bar{K}$, which already holds for the Gaussian kernel with $\bar{K} = (2\pi)^{-1/2}$. For unbounded kernels satisfying `Definition 17.1` and `Definition 17.2`, splitting integrals into $\lbrace\vert u\vert \le \delta/h\rbrace$ and $\lbrace\vert u\vert \gt \delta/h\rbrace$ (Parzen (1962, Theorem 1A) and Parzen (1962, Theorem 2A)) replaces compact support in every theorem of Chapter 17 whenever either $\Vert f\Vert _ \infty \lt \infty$ (controlling tail integrals by $\Vert f\Vert _ \infty \delta^{-2}\int _ {\vert u\vert \gt \delta/h} u^2 K(u)\thinspace du \to 0$ and $\Vert f\Vert _ \infty \int _ {\vert u\vert \gt \delta/h} K(u)^2\thinspace du \to 0$ via `Theorem A.26`) or $\lim _ {\vert u\vert\to\infty}\vert u\vert^3 K(u) = 0$ (which holds for $K = \phi$ and controls tail integrals against arbitrary $f \in L^1(ℝ)$ via $\sup _ {\vert v - x\vert \gt \delta} h^{-3}K((v - x)/h) \le \delta^{-3}\sup _ {\vert u\vert \gt \delta/h}\vert u\vert^3 K(u) \to 0$).

**Note.** Section 17.16 Technical Proofs. Source passage: Ch_17/Ch_17.md, lines 596-596; manuscript p. 352.

**Note (references).** (1) Parzen, Emanuel (1962): “On estimation of a probability density function and mode,” *The Annals of Mathematical Statistics*, 33, 1065-1076. · [DOI 10.1214/aoms/1177704472](https://doi.org/10.1214/aoms/1177704472)
