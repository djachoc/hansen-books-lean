[Probability and Statistics: records](../README.md) / [`ch17`](README.md)

### Result (17.10 roughness as a derivative expectation)

**Depends on:** Definition (17.10 integrated squared density derivative)

**Regime.** Density f and integer m ≥ 0 in the section’s repeated integration-by-parts calculation.

**Delivers.** Representation of derivative roughness by the expectation of an even-order derivative.

**Statement.**

$$
    S _ {m}=(-1)^{m} \int _ {-\infty}^{\infty} f^{(2 m)}(x) f(x) d x=(-1)^{m} 𝔼\left[f^{(2 m)}(X)\right]
$$

**Proof.**
By $m$ applications of integration-by-parts we can calculate that

$$
    S _ {m}=(-1)^{m} \int _ {-\infty}^{\infty} f^{(2 m)}(x) f(x) d x=(-1)^{m} 𝔼\left[f^{(2 m)}(X)\right]
$$

where the second equality uses the fact that $f(x)$ is the density of $X$.

**Note (addendum).** Mathematical completion: At $m = 0$, $S _ 0 = \int _ {-\infty}^\infty f(x)^2\thinspace dx = 𝔼[f(X)]$ holds for every density $f \in L^2(ℝ)$ without integration by parts. For $m \ge 1$, the $m$-fold integration-by-parts identity (`Theorem A.21`) requires stronger regularity than $S _ m \lt \infty$ alone: assume $f \in C^{2m-1}(ℝ)$ with locally absolutely continuous $f^{(2m-1)}$ on $ℝ$, $f^{(m)} \in L^2(ℝ)$, $f^{(2m)} f \in L^1(ℝ)$ (so $𝔼\vert f^{(2m)}(X)\vert = \int _ {-\infty}^\infty \vert f^{(2m)}(x)\vert f(x)\thinspace dx \lt \infty$ by `Definition 2.12`), and vanishing boundary pairings $\lim _ {j \to \infty}[f^{(m+k-1)}(x)f^{(m-k)}(x)] _ {A _ j}^{B _ j} = 0$ for $k = 1, \dots, m$ along sequences $A _ j \to -\infty$, $B _ j \to +\infty$ (which holds automatically whenever $f^{(r)} \in L^2(ℝ)$ for all $0 \le r \le 2m - 1$, since $\sum _ {k=1}^m \vert f^{(m+k-1)}(x)f^{(m-k)}(x)\vert \in L^1(ℝ)$ forces sequences of endpoints where the integrand tends to ${0}$). Without global $C^{2m-1}$ smoothness the identity fails even in sign: for the Laplace density $f(x) = \frac{1}{2}e^{-\vert x\vert}$ at $m = 1$, $f'(x) = -\frac{1}{2}\mathop{\mathrm{sgn}}\nolimits(x)e^{-\vert x\vert} \in L^2(ℝ)$ gives $S _ 1 = \int _ {-\infty}^\infty (f'(x))^2\thinspace dx = +\frac{1}{4}$, whereas on $ℝ \setminus \lbrace0\rbrace$ the classical second derivative is $f''(x) = \frac{1}{2}e^{-\vert x\vert}$, giving $(-1)^1\int _ {ℝ\setminus\lbrace0\rbrace} f''(x)f(x)\thinspace dx = -\frac{1}{4} \ne S _ 1$ because the kink jump $\Delta f'(0) = -1$ contributes $-\Delta f'(0)f(0) = +\frac{1}{2}$ at $x = 0$.

**Note.** The integral identity and the adjoining sentences give the book’s integration-by-parts argument and its conversion to an expectation. Section 17.10 Sheather-Jones Bandwidth. Source passage: Ch_17/Ch_17.md, lines 423-425; proof lines 421-427; manuscript p. 347.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch17/NormalReferenceAndRoughness.lean#L63-L111). Also: [`result_17_10_roughness_derivative_expectation_zero`](../../../lean/Hansen_PSE/Ch17/NormalReferenceAndRoughness.lean#L113-L128)
