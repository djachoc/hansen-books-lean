[Econometrics: records](../README.md) / [`ch19`](README.md)

### Theorem 19.4

**Depends on:** Definition 19.1, Definition 19.2, Definition (19.3 common normalized second-order kernels), Definition (19.8 AMSE and AIMSE), Theorem 19.3, hansen_2022_probabilitystatistics :: Theorem 17.4

**Regime.** normalized second-order kernels evaluated at the AIMSE-optimal bandwidth h_0; inherited: Definition 19.1, Definition 19.2, Definition (19.8 AMSE and AIMSE), Theorem 19.3

**Delivers.** optimality of the Epanechnikov kernel for minimizing AIMSE (19.5) of the Nadaraya-Watson and local linear estimators

**Statement.**
**Theorem 19.4** The AIMSE (19.5) of the Nadaraya-Watson and Local Linear regression estimators is minimized by the Epanechnikov kernel.

**Referenced equations:**

$$
    \mathop{\mathrm{AIMSE}}\nolimits \stackrel{\text { def }}{=} \int _ {S} \mathop{\mathrm{AMSE}}\nolimits(x) f(x) w(x) d x=\int _ {S}\left(h^{4} B(x)^{2}+\frac{R _ {K} \sigma^{2}(x)}{n h f(x)}\right) f(x) w(x) d x=h^{4} \bar{B}+\frac{R _ {K}}{n h} \bar{\sigma}^{2} \qquad (19.5)
$$

$$
    h _ {0}=\left(\frac{R _ {K} \bar{\sigma}^{2}}{4 \bar{B}}\right)^{1 / 5} n^{-1 / 5} . \qquad (19.6)
$$

**Proof.**
Inserting (19.6) into (19.5) plus some algebra we find that the AIMSE using the optimal bandwidth is

$$
    \mathop{\mathrm{AIMSE}}\nolimits _ {0} \simeq 1.65\left(R _ {K}^{4} \bar{B} \bar{\sigma}^{8}\right)^{1 / 5} n^{-4 / 5} .
$$

This depends on the kernel $K(u)$ only through the constant $R _ {K}$. Since the Epanechnikov kernel has the smallest value ${ }^{1}$ of $R _ {K}$ it is also the kernel which produces the smallest AIMSE. This is true for both the NW and LL estimators.

**Note (addendum).** Mathematical completion (exact constant and self-contained proof of Epanechnikov optimality): Assuming $0 \lt \bar{B}, \bar{\sigma}^{2} \lt \infty$ and optimizing over kernels $K$ satisfying `Definition 19.1` and `Definition 19.2`, substituting $h _ {0} = (R _ {K}\bar{\sigma}^{2}/(4\bar{B}))^{1/5}n^{-1/5}$ from (19.6) into (19.5) yields the exact minimized AIMSE $\mathop{\mathrm{AIMSE}}\nolimits _ {0}(K) = (4^{-4/5} + 4^{1/5})(R _ {K}^{4}\bar{B}\bar{\sigma}^{8})^{1/5}n^{-4/5} = 5\cdot 4^{-4/5}(R _ {K}^{4}\bar{B}\bar{\sigma}^{8})^{1/5}n^{-4/5}$, where $5\cdot 4^{-4/5} \approx 1.64938 \simeq 1.65$. Because $r \mapsto r^{4/5}$ is strictly increasing on $(0, \infty)$, minimizing $\mathop{\mathrm{AIMSE}}\nolimits _ {0}(K)$ (or minimizing (19.5) at any fixed $h \gt 0$) is equivalent to minimizing $R _ {K} = \int _ {-\infty}^{\infty} K(u)^{2}\thinspace du$ subject to $K(u) \ge 0$, $\int _ {-\infty}^{\infty} K(u)\thinspace du = 1$, and $\int _ {-\infty}^{\infty} u^{2}K(u)\thinspace du = 1$ (nonnegativity $K \ge 0$ is indispensable, as signed kernels on $[-L, L]$ achieve $R _ {K} = O(L^{-1}) \to 0$; for unnormalized kernels with $\kappa _ {2}(K) = \int u^{2}K(u)\thinspace du \ne 1$, $\mathop{\mathrm{AIMSE}}\nolimits _ {0}(K)$ depends on the scale-invariant functional $\kappa _ {2}(K)^{2/5}R _ {K}^{4/5}$, which reduces to the normalized problem via `Definition 19.2`). To prove $R _ {K} \ge R _ {K _ {\ast}}$ directly without heuristic Lagrange multipliers (cf. `hansen_2022_probabilitystatistics :: Theorem 17.4`; Hodges and Lehmann (1956); Epanechnikov (1969)), define $q(u) := \frac{3}{4\sqrt{5}}(1 - u^{2}/5)$ and the normalized Epanechnikov kernel $K _ {\ast}(u) := \max(q(u), 0) = q(u)\mathbb{1}\lbrace\vert u\vert \lt \sqrt{5}\rbrace$, which satisfies $\int _ {-\infty}^{\infty} K _ {\ast}(u)\thinspace du = 1$, $\int _ {-\infty}^{\infty} u^{2}K _ {\ast}(u)\thinspace du = 1$, and $R _ {K _ {\ast}} = \int _ {\vert u\vert\lt\sqrt{5}} K _ {\ast}(u)q(u)\thinspace du = \frac{3}{4\sqrt{5}}(1 - \frac{1}{5}) = \frac{3\sqrt{5}}{25}$. For any measurable $K \ge 0$ with $\int _ {-\infty}^{\infty} K(u)\thinspace du = 1$, $\int _ {-\infty}^{\infty} u^{2}K(u)\thinspace du = 1$, and $R _ {K} \lt \infty$, linearity gives $\int _ {-\infty}^{\infty} K(u)q(u)\thinspace du = \frac{3}{4\sqrt{5}}(1 - \frac{1}{5}) = R _ {K _ {\ast}}$; since $K _ {\ast}(u) - q(u) = 0$ on $\vert u\vert \lt \sqrt{5}$ and $K _ {\ast}(u) - q(u) = \frac{3}{20\sqrt{5}}(u^{2} - 5) \ge 0$ on $\vert u\vert \ge \sqrt{5}$, expanding $\int _ {-\infty}^{\infty}(K(u) - K _ {\ast}(u))^{2}\thinspace du \ge 0$ yields the exact identity $R _ {K} - R _ {K _ {\ast}} = \int _ {-\infty}^{\infty}(K(u) - K _ {\ast}(u))^{2}\thinspace du + \frac{3}{10\sqrt{5}}\int _ {\vert u\vert\ge\sqrt{5}}(u^{2} - 5)K(u)\thinspace du \ge 0$, with equality if and only if $K = K _ {\ast}$ Lebesgue-a.e.

**Note.** Derived immediately before the boxed statement by substituting (19.6) into (19.5) to obtain $\mathop{\mathrm{AIMSE}}\nolimits _ 0$ proportional to $R _ K^{4/5}$ and appealing (via Footnote 1) to Theorem 17.4 of *Probability and Statistics for Economists*. Section 19.8 AIMSE. Source passage: Ch_19/Ch_19.md, lines 326-326; proof lines 318-324; manuscript p. 681.

**Note (references).** (1) Epanechnikov, V. A. (1969): “Non-parametric estimation of a multivariate probability density,” *Theory of Probability & Its Applications*, 14, 153-158. · [DOI 10.1137/1114019](https://doi.org/10.1137/1114019) (2) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists) (3) Hodges, Joseph L., Jr. and Erich L. Lehmann (1956): “The efficiency of some nonparametric competitors of the *t*-test,” *Annals of Mathematical Statistics*, 27, 324-335. · [DOI 10.1214/aoms/1177728261](https://doi.org/10.1214/aoms/1177728261)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch19/BandwidthAndRoughness.lean#L273-L303). Also: [`theorem_19_4_unique`](../../../lean/Hansen_METRICS/Ch19/BandwidthAndRoughness.lean#L305-L317)
