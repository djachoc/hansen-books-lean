[Probability and Statistics: records](../README.md) / [`ch15`](README.md)

### Theorem 15.4

**Depends on:** none

**Regime.** Multivariate normal X with mean θ and covariance V and an absolutely continuous vector function g.

**Delivers.** Stein’s identity relating a normal cross moment to the expected trace of the derivative.

**Statement.**
**Theorem 15.4 Stein’s Lemma**. If $X \sim \mathrm{\nobreakspace N}(\theta, 𝑽)$ and $g(x): ℝ^{K} \rightarrow ℝ^{K}$ is absolutely continuous then

$$
    𝔼\left[g(X)^{\prime} 𝑽^{-1}(X-\theta)\right]=𝔼\left[\mathop{\mathrm{tr}}\nolimits\left(\frac{\partial}{\partial x} g(X)^{\prime}\right)\right] .
$$

**Proof.**
For simplicity assume $𝑽=𝑰 _ {K}$.

Since the multivariate normal density is $\phi(x)=(2 \pi)^{-K / 2} \exp \left(-x^{\prime} x / 2\right)$ then

$$
    \frac{\partial}{\partial x} \phi(x-\theta)=-(x-\theta) \phi(x-\theta) .
$$

By integration by parts

$$
    \begin{aligned}
    𝔼\left[g(X)^{\prime}(X-\theta)\right] & =\int g(x)^{\prime}(x-\theta) \phi(x-\theta) d x \cr
    & =-\int g(x)^{\prime} \frac{\partial}{\partial x} \phi(x-\theta) d x \cr
    & =\int \mathop{\mathrm{tr}}\nolimits\left(\frac{\partial}{\partial x} g(x)^{\prime}\right) \phi(x-\theta) d x \cr
    & =𝔼\left[\mathop{\mathrm{tr}}\nolimits\left(\frac{\partial}{\partial x} g(X)^{\prime}\right)\right] .
    \end{aligned}
$$

This is the stated result.

**Note (addendum).** Mathematical completion: Both the statement and the proof omit essential conditions and steps (Stein (1981, Lemma 1); Tsybakov (2009, Lemma 3.6); Chen, Goldstein and Shao (2011, Lemma 2.1)): (1) *Complete hypotheses*: Assume $𝑽 \gt 0$, $g : ℝ^{K} \to ℝ^{K}$ has a representative locally absolutely continuous on almost every line parallel to each coordinate axis (the weak-derivative / ACL property; Bass (2024, Theorem 14.16)), $𝔼\Vert g(X)\Vert \lt \infty$, and $𝔼\Vert\frac{\partial}{\partial x}g(X)^{\prime}\Vert \lt \infty$ (where $[\frac{\partial}{\partial x}g(x)^{\prime}] _ {ab} = \partial g _ {b}(x)/\partial x _ {a}$ per `Definition A.14`). Smoothness or local absolute continuity alone without integrability is false: for $K = 1$, $X \sim \mathrm{N}(0, 1)$, and $g(x) = \Phi(x)/\phi(x) \in C^{\infty}(ℝ)$, $[g(x)\phi(x)]^{\prime} = \phi(x)$ gives $\int _ {-\infty}^{\infty}(g^{\prime}(x) - xg(x))\phi(x)\thinspace dx = 1 \ne 0$ because $\lim _ {x \to +\infty}g(x)\phi(x) = 1$ fails to vanish (and $𝔼\vert Xg(X)\vert = 𝔼\vert g^{\prime}(X)\vert = \infty$). (2) *Rigorous coordinate proof for* $𝑽 = 𝑰 _ {K}$: Centering $Z = X - \theta \sim \mathrm{N}(0, 𝑰 _ {K})$ and setting $\tilde{g}(z) = g(\theta + z)$, fix $j \in \lbrace1, \dots, K\rbrace$. Averaging $\vert\tilde{g} _ {j}(z _ {-j}, 0)\vert \le \vert\tilde{g} _ {j}(z _ {-j}, u)\vert + \int _ {-1}^{1}\vert\partial _ {j}\tilde{g} _ {j}(z _ {-j}, t)\vert\thinspace dt$ over $u \in [-1, 1]$ against $\phi _ {1}(u)\thinspace du$ gives $𝔼\vert\tilde{g} _ {j}(Z _ {-j}, 0)\vert \le (2\Phi(1) - 1)^{-1}𝔼\vert\tilde{g} _ {j}(Z)\vert + \sqrt{2\pi e}\thinspace 𝔼\vert\partial _ {j}\tilde{g} _ {j}(Z)\vert \lt \infty$, so $𝔼[Z _ {j}\tilde{g} _ {j}(Z _ {-j}, 0)] = 𝔼[Z _ {j}]𝔼[\tilde{g} _ {j}(Z _ {-j}, 0)] = 0$. For a.e. $z _ {-j}$, Bass (2024, Theorem 14.16) gives $\tilde{g} _ {j}(z) - \tilde{g} _ {j}(z _ {-j}, 0) = \int _ {0}^{z _ {j}}\partial _ {j}\tilde{g} _ {j}(z _ {-j}, t)\thinspace dt$. Using $\int _ {t}^{\infty}z _ {j}\phi _ {1}(z _ {j})\thinspace dz _ {j} = \phi _ {1}(t)$ ($t \gt 0$) and $\int _ {-\infty}^{t}(-z _ {j})\phi _ {1}(z _ {j})\thinspace dz _ {j} = \phi _ {1}(t)$ ($t \lt 0$), Tonelli's theorem (Bass (2024, Theorem 11.3)) and then Fubini's theorem (`Theorem A.23`) yield $𝔼\vert Z _ {j}(\tilde{g} _ {j}(Z) - \tilde{g} _ {j}(Z _ {-j}, 0))\vert \le 𝔼\vert\partial _ {j}\tilde{g} _ {j}(Z)\vert \lt \infty$ and $𝔼[\tilde{g} _ {j}(Z)Z _ {j}] = 𝔼[\partial _ {j}\tilde{g} _ {j}(Z)]$; summing over $j = 1, \dots, K$ gives $𝔼[g(X)^{\prime}(X - \theta)] = 𝔼[\mathop{\mathrm{tr}}\nolimits(\frac{\partial}{\partial x}g(X)^{\prime})]$. (3) *Completing the omitted general-*$𝑽$ *case*: Since the nondegenerate Gaussian density is strictly positive on compact balls, ACL plus $𝔼\Vert g(X)\Vert + 𝔼\Vert\frac{\partial}{\partial x}g(X)^{\prime}\Vert \lt \infty$ implies $g \in W^{1,1} _ {\mathrm{loc}}(ℝ^{K}; ℝ^{K})$, which is invariant under invertible affine maps. With $𝑽^{1/2} \gt 0$ from Horn and Johnson (2012, Theorem 7.2.6), set $Z = 𝑽^{-1/2}(X - \theta) \sim \mathrm{N}(0, 𝑰 _ {K})$ (`Theorem 5.15`) and $h(z) = 𝑽^{-1/2}g(\theta + 𝑽^{1/2}z) \in W^{1,1} _ {\mathrm{loc}}(ℝ^{K}; ℝ^{K})$, whose weak Jacobian satisfies $\frac{\partial}{\partial z}h(z)^{\prime} = 𝑽^{1/2}(\frac{\partial}{\partial x}g(\theta + 𝑽^{1/2}z)^{\prime})𝑽^{-1/2}$ a.e. Applying the $𝑰 _ {K}$ result to $(Z, h)$ and `Result (A.11 cyclic property of trace)` gives $𝔼[g(X)^{\prime}𝑽^{-1}(X - \theta)] = 𝔼[h(Z)^{\prime}Z] = 𝔼[\mathop{\mathrm{tr}}\nolimits(\frac{\partial}{\partial z}h(Z)^{\prime})] = 𝔼[\mathop{\mathrm{tr}}\nolimits(𝑽^{1/2}\frac{\partial}{\partial x}g(X)^{\prime}𝑽^{-1/2})] = 𝔼[\mathop{\mathrm{tr}}\nolimits(\frac{\partial}{\partial x}g(X)^{\prime})]$.

**Note.** The book proves the displayed identity for identity covariance by integration by parts. Section 15.4 James-Stein Shrinkage Estimator. Source passage: Ch_15/Ch_15.md, lines 167-171; proof lines 300-319; manuscript p. 308.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Chen, L.H.Y., Goldstein, L. and Shao, Q.-M. (2011). "Normal Approximation by Stein's Method." Probability and Its Applications. Springer-Verlag Berlin Heidelberg. · [DOI 10.1007/978-3-642-15007-4](https://doi.org/10.1007/978-3-642-15007-4) · ISBN 978-3-642-15006-7 (3) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (4) Stein, Charles M. (1981): “Estimation of the mean of a multivariate normal distribution,” *The Annals of Statistics*, 9, 1135-1151. · [DOI 10.1214/aos/1176345632](https://doi.org/10.1214/aos/1176345632) (5) Tsybakov, Alexandre B. (2009): *Introduction to Nonparametric Estimation*, Springer. · [DOI 10.1007/b13794](https://doi.org/10.1007/b13794) · [ISBN 978-0-387-79051-0](https://openlibrary.org/isbn/9780387790510)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch15/SteinAndJamesStein.lean#L57-L107). Also: [`theorem_15_4_lipschitz`](../../../lean/Hansen_PSE/Ch15/SteinAndJamesStein.lean#L26-L38), [`theorem_15_4_contDiff`](../../../lean/Hansen_PSE/Ch15/SteinAndJamesStein.lean#L40-L55)
