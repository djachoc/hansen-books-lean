[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Definition 18.2

**Depends on:** Definition (18.2 sample average function)

**Statement.**
**Definition 18.2** A function $g(x, \theta)$ has an **envelope function** $G(x)$ if $\Vert g(x, \theta)\Vert \leq G(x)\lt\infty$ for every $x \in 𝒳$ and $\theta \in \Theta$.

**Note (addendum).** Mathematical completion: For Lebesgue expectations and $L _ {r}(Q)$ norms such as $𝔼[G(X)]$, $𝔼[G(X)^{2}]$, and $\Vert G\Vert _ {Q, r}$ in Definition 18.3, Theorem 18.2, Theorem 18.4, Theorem 18.6, and Theorem 18.7 to be well-defined, the envelope $G : 𝒳 \to [0, \infty)$ must be required to be Borel measurable, because the pointwise supremum $G _ {\mathrm{sup}}(x) := \sup _ {\theta \in \Theta}\Vert g(x, \theta)\Vert$ over an uncountable parameter space $\Theta$ need not be Borel measurable even when $x \mapsto g(x, \theta)$ is measurable for each $\theta \in \Theta$ (for a fixed Borel probability measure $P$, if $G _ {\mathrm{sup}}(x) \lt \infty$ everywhere, one can pass to its minimal $P$-measurable majorant $G^{\ast}$ via van der Vaart and Wellner (2023, Lemma 1.2.1) and Kosorok (2008, Lemma 6.3); see van der Vaart and Wellner (2023, Section 2.1)).

**Note.** Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 108-108; manuscript p. 359.

**Note (references).** (1) Kosorok, M.R. (2008). "Introduction to Empirical Processes and Semiparametric Inference." Springer Series in Statistics. Springer, New York. · [DOI 10.1007/978-0-387-74978-5](https://doi.org/10.1007/978-0-387-74978-5) · ISBN 978-0-387-74977-8 (2) van der Vaart, A. W. and Wellner, J. A. (2023). Weak Convergence and Empirical Processes: With Applications to Statistics, 2nd ed. Springer Series in Statistics. Springer, Cham. · [DOI 10.1007/978-3-031-29040-4](https://doi.org/10.1007/978-3-031-29040-4)
