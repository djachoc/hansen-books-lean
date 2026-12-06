[Econometrics: records](../README.md) / [`ch12`](README.md)

### Definition 12.1

**Depends on:** Definition (12.4 exogenous regressor and partitioned structural equation)

**Statement.**
**Definition 12.1** The ${\ell \times 1}$ random vector $Z$ is an **instrumental variable** for (12.3) if

$$
    \begin{aligned}
    𝔼[Z e] & =0  \qquad (12.5)
    \end{aligned}
$$

$$
    \begin{aligned}
    𝔼\left[Z Z^{\prime}\right] & \gt0  \qquad (12.6)
    \end{aligned}
$$

$$
    \begin{aligned}
    \mathop{\mathrm{rank}}\nolimits\left(𝔼\left[Z X^{\prime}\right]\right) & =k . \qquad (12.7)
    \end{aligned}
$$

**Referenced equations:**

$$
    Y=X _ {1}^{\prime} \beta _ {1}+X _ {2}^{\prime} \beta _ {2}+e . \qquad (12.3)
$$

**Note (addendum).** Mathematical completion: Well-posedness of (12.5)–(12.7) on $(\Omega, ℱ, ℙ)$ requires Borel measurability of $(Y, X, Z)$ and integrability of the products $Z e$, $ZZ^{\prime}$, and $ZX^{\prime}$, which is guaranteed via `Result (Cauchy-Schwarz Inequality B.32)` by the $L^{2}$ conditions $𝔼[e^{2}] \lt \infty$ (equivalently $𝔼[Y^{2}] \lt \infty$ given $𝔼\Vert X\Vert^{2} \lt \infty$), $𝔼\Vert X\Vert^{2} \lt \infty$, and $𝔼\Vert Z\Vert^{2} \lt \infty$ (`Assumption 12.1`). Three algebraic properties hold immediately: (1) Symmetric positive definiteness $𝔼[ZZ^{\prime}] \gt 0$ in (12.6) means $c^{\prime}𝔼[ZZ^{\prime}]c = 𝔼[(c^{\prime}Z)^{2}] \gt 0$ for every $c \in ℝ^{\ell} \setminus \lbrace0\rbrace$, equivalently $ℙ(c^{\prime}Z = 0) \lt 1$ for all $c \neq 0$ (no non-trivial a.s. linear dependency among the components of $Z$). (2) Since $𝔼[ZX^{\prime}] \in ℝ^{\ell \times k}$ satisfies $\mathop{\mathrm{rank}}\nolimits(𝔼[ZX^{\prime}]) \le \min(\ell, k)$, the full-rank relevance condition (12.7) forces the *order condition* $\ell \ge k$ as a necessary—but not sufficient—algebraic prerequisite. (3) For any nonsingular transformation $𝑪 \in \mathrm{GL} _ {\ell}(ℝ)$, $Z$ satisfies (12.5)–(12.7) if and only if $\widetilde{Z} := 𝑪Z$ satisfies (12.5)–(12.7), since $𝔼[\widetilde{Z}e] = 𝑪𝔼[Ze]$, $𝔼[\widetilde{Z}\widetilde{Z}^{\prime}] = 𝑪𝔼[ZZ^{\prime}]𝑪^{\prime} \gt 0$ (`Theorem A.4`), and $\mathop{\mathrm{rank}}\nolimits(𝑪𝔼[ZX^{\prime}]) = \mathop{\mathrm{rank}}\nolimits(𝔼[ZX^{\prime}])$.

**Note.** Defines an ${\ell \times 1}$ instrumental variable vector $Z$ via instrument exogeneity (12.5), positive-definite instrument second-moment matrix (12.6), and the full-rank relevance condition (12.7). Section 12.5 Instruments. Source passage: Ch_12/Ch_12.md, lines 201-219; manuscript p. 336.
