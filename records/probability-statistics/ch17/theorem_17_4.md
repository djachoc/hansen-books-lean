[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Theorem 17.4

**Depends on:** Definition (17.7 asymptotic integrated mean squared error), Definition 17.2, Definition (17.3 common normalized kernels)

**Regime.** Deterministic AIMSE comparison among nonnegative normalized second-order kernels. inherited: Definition 17.1, Definition 17.2.

**Delivers.** AIMSE optimality of the Epanechnikov kernel.

**Statement.**
**Theorem 17.4** AIMSE is minimized by the Epanechnikov kernel.

**Referenced equations:**

$$
    \text { AIMSE }=\frac{1}{4} R\left(f^{\prime \prime}\right) h^{4}+\frac{R _ {K}}{n h} \qquad (17.10)
$$

**Proof.**
Expression (17.10) shows that the choice of kernel function affects the AIMSE only through $R _ {K}$. This means that the kernel with the smallest $R _ {K}$ will have the smallest AIMSE. As shown by Hodges and Lehmann (1956), $R _ {K}$ is minimized by the Epanechnikov kernel. This means that density estimation with the Epanechnikov kernel is AIMSE efficient. This observation led Epanechnikov (1969) to recommend this kernel for density estimation.

We now show Theorem 17.4. To do so we use the calculus of variations. Construct the Lagrangian

$$
    ℒ\left(K, \lambda _ {1}, \lambda _ {2}\right)=\int _ {-\infty}^{\infty} K(u)^{2} d u-\lambda _ {1}\left(\int _ {-\infty}^{\infty} K(u) d u-1\right)-\lambda _ {2}\left(\int _ {-\infty}^{\infty} u^{2} K(u) d u-1\right).
$$

The first term is $R _ {K}$. The constraints are that the kernel integrates to one and the second moment is 1. Taking the derivative with respect to $K(u)$ and setting to zero we obtain

$$
    \frac{d}{d K(u)} ℒ\left(K, \lambda _ {1}, \lambda _ {2}\right)=\left(2 K(u)-\lambda _ {1}-\lambda _ {2} u^{2}\right) \mathbb{1}\lbrace K(u) \geq 0\rbrace=0 .
$$

Solving for $K(u)$ we find the solution

$$
    K(u)=\frac{1}{2}\left(\lambda _ {1}+\lambda _ {2} u^{2}\right) \mathbb{1}\left\lbrace\lambda _ {1}+\lambda _ {2} u^{2} \geq 0\right\rbrace
$$

which is a truncated quadratic.

The constants $\lambda _ {1}$ and $\lambda _ {2}$ may be found by seting $\int _ {-\infty}^{\infty} K(u) d u=1$ and $\int _ {-\infty}^{\infty} u^{2} K(u) d u=1$. After some algebra we find the solution is the Epanechnikov kernel as listed in Table 17.1.

**Note (addendum).** The displayed first-order equation uses the indicator of K(u) ≥ 0, which is one even where the kernel vanishes. Stationarity on the positive support and the inequality at zero are distinct conditions for this constrained minimum.

**Note (addendum).** Mathematical completion (valid proof of Epanechnikov optimality): Under `Definition 17.1` and `Definition 17.2` ($\mu _ 2(K) = 1$), $\mathop{\mathrm{AIMSE}}\nolimits(h)$ in (17.10) at any fixed $h \gt 0$ (and $\mathop{\mathrm{AIMSE}}\nolimits _ 0(K) = \frac{5}{4}R(f'')^{1/5}R _ K^{4/5}n^{-4/5}$ at each kernel's optimal bandwidth when $0 \lt R(f'') \lt \infty$) is strictly increasing in $R _ K = \int _ {-\infty}^\infty K(u)^2\thinspace du$ (cf. `hansen_2022_econometrics :: Theorem 19.4`). Note two crucial scope qualifications: first, the nonnegativity constraint $K(u) \ge 0$ (item 1 of `Definition 17.1`) is indispensable—without $K \ge 0$, signed kernels on $[-L, L]$ with $\int _ {-L}^L K(u)\thinspace du = 1$ and $\int _ {-L}^L u^2 K(u)\thinspace du = 1$ achieve $R _ K = O(L^{-1}) \to 0$ as $L \to \infty$, and higher-order/sinc kernels achieve $o(n^{-4/5})$ risk on smoother densities (Tsybakov (2009, Proposition 1.7)); second, Epanechnikov minimizes leading *asymptotic* $\mathop{\mathrm{AIMSE}}\nolimits$ over nonnegative second-order kernels, whereas in *exact* finite-sample $\mathop{\mathrm{IMSE}}\nolimits$ over general symmetric $L^1 \cap L^2$ kernels its Fourier transform oscillates below ${0}$ so it is inadmissible in the sense of Tsybakov (2009, Definition 1.6) by Tsybakov (2009, Proposition 1.8) and Tsybakov (2009, Corollary 1.1) (Cline (1988)). To supply a complete, non-heuristic proof of $R _ K \ge R _ {K _ \ast}$ over all measurable $K : ℝ \to [0, \infty)$ with $\int _ {-\infty}^\infty K(u)\thinspace du = 1$ and $\int _ {-\infty}^\infty u^2 K(u)\thinspace du = 1$ (and solve explicitly for the omitted multipliers $\lambda _ 1 = \frac{3}{2\sqrt{5}}$ and $\lambda _ 2 = -\frac{3}{10\sqrt{5}}$), let $q(u) := \frac{1}{2}(\lambda _ 1 + \lambda _ 2 u^2) = \frac{3}{4\sqrt{5}}\negthinspace\left(1 - \frac{u^2}{5}\right)$ on $ℝ$ and let $K _ \ast(u) := \max(q(u), 0) = q(u)\mathbb{1}\lbrace\vert u\vert \lt \sqrt{5}\rbrace$ be the normalized Epanechnikov kernel, which satisfies $\int _ {-\infty}^\infty K _ \ast(u)\thinspace du = 1$, $\int _ {-\infty}^\infty u^2 K _ \ast(u)\thinspace du = 1$, and $R _ {K _ \ast} = \int _ {\vert u\vert \lt \sqrt{5}} K _ \ast(u)q(u)\thinspace du = \frac{3}{4\sqrt{5}}\negthinspace\left(1 - \frac{1}{5}\right) = \frac{3\sqrt{5}}{25}$. Assuming $R _ K \lt \infty$ (otherwise $R _ K = \infty \gt R _ {K _ \ast}$ is trivial), linearity (`Theorem A.17`) gives $\int _ {-\infty}^\infty K(u)q(u)\thinspace du = \frac{3}{4\sqrt{5}}\negthinspace\left(\int _ {-\infty}^\infty K(u)\thinspace du - \frac{1}{5}\int _ {-\infty}^\infty u^2 K(u)\thinspace du\right) = \frac{3\sqrt{5}}{25} = R _ {K _ \ast}$. Since $K _ \ast(u) - q(u) = 0$ for $\vert u\vert \lt \sqrt{5}$ and $K _ \ast(u) - q(u) = \frac{3}{20\sqrt{5}}(u^2 - 5) \ge 0$ for $\vert u\vert \ge \sqrt{5}$ (strictly ${\gt 0}$ for $\vert u\vert \gt \sqrt{5}$), expanding $\int _ {-\infty}^\infty (K(u) - K _ \ast(u))^2\thinspace du \ge 0$ yields the exact identity $R _ K - R _ {K _ \ast} = \int _ {-\infty}^\infty (K(u) - K _ \ast(u))^2\thinspace du + 2\int _ {-\infty}^\infty K(u)(K _ \ast(u) - q(u))\thinspace du = \int _ {-\infty}^\infty (K(u) - K _ \ast(u))^2\thinspace du + \frac{3}{10\sqrt{5}}\int _ {\vert u\vert \ge \sqrt{5}} (u^2 - 5)K(u)\thinspace du \ge 0$, with equality if and only if $K = K _ \ast$ Lebesgue-a.e. on $ℝ$ (Hodges and Lehmann (1956); Epanechnikov (1969); Tsybakov (2009, Section 1.2.4)).

**Note.** The opening paragraph of Section 17.8 reduces the problem to minimizing kernel roughness. After the efficiency comparison, the book solves the variational problem. Section 17.8 Optimal Kernel. Source passage: Ch_17/Ch_17.md, lines 304-304; proof lines 302-302, 324-344; manuscript p. 344.

**Note (references).** (1) Cline, Daren B. H. (1988): “Admissible kernel estimators of a multivariate density,” *The Annals of Statistics*, 16, 1421-1427. · [DOI 10.1214/aos/1176351046](https://doi.org/10.1214/aos/1176351046) (2) Epanechnikov, V. A. (1969): “Non-parametric estimation of a multivariate probability density,” *Theory of Probability & Its Applications*, 14, 153-158. · [DOI 10.1137/1114019](https://doi.org/10.1137/1114019) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (4) Hodges, Joseph L., Jr. and Erich L. Lehmann (1956): “The efficiency of some nonparametric competitors of the *t*-test,” *Annals of Mathematical Statistics*, 27, 324-335. · [DOI 10.1214/aoms/1177728261](https://doi.org/10.1214/aoms/1177728261) (5) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/IMSEAndEpanechnikov.lean#L557-L672)
