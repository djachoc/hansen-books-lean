[Econometrics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.22

**Depends on:** Definition 14.2, Definition 14.3, Definition (14.7 ergodicity), Definition (14.24 AR(2) process and companion VAR(1) form), Theorem 15.6

**Regime.** AR(2) process (14.31) with strictly stationary and ergodic white noise e_t, E&#124;e_t&#124; < infty, and eigenvalues &#124;lambda_j&#124; < 1 in (14.34) (equivalently (14.35)-(14.37))

**Delivers.** absolute convergence, strict stationarity, and ergodicity of Y_t, and equivalence of &#124;lambda_j&#124; < 1 with the triangle inequalities (14.35)-(14.37)

**Statement.**
**Theorem 14.22** If $𝔼\left\vert e _ {t}\right\vert\lt\infty$ and $\left\vert\lambda _ {j}\right\vert\lt1$ for $\lambda _ {j}$ defined in (14.34), or equivalently if the inequalities (14.35)-(14.37) hold, then the AR(2) process (14.31) is absolutely convergent, strictly stationary, and ergodic.

**Referenced equations:**

$$
    Y _ {t}=\alpha _ {0}+\alpha _ {1} Y _ {t-1}+\alpha _ {2} Y _ {t-2}+e _ {t} \qquad (14.31)
$$

$$
    \widetilde{Y} _ {t}=𝑨 \widetilde{Y} _ {t-1}+\widetilde{e} _ {t} \qquad (14.33)
$$

$$
    \lambda _ {j}=\frac{\alpha _ {1} \pm \sqrt{\alpha _ {1}^{2}+4 \alpha _ {2}}}{2} . \qquad (14.34)
$$

$$
    \begin{aligned}
    \alpha _ {1}+\alpha _ {2} & \lt1  \qquad (14.35)
    \end{aligned}
$$

$$
    \begin{aligned}
    \alpha _ {2}-\alpha _ {1} & \lt1  \qquad (14.36)
    \end{aligned}
$$

$$
    \begin{aligned}
    \alpha _ {2} & \gt-1 . \qquad (14.37)
    \end{aligned}
$$

**Proof.**
In the text we showed that $\left\vert\lambda _ {j}\right\vert\lt1$ is sufficient for $Y _ {t}$ to be strictly stationary and ergodic. We now verify that $\left\vert\lambda _ {j}\right\vert\lt1$ is equivalent to (14.35)-(14.37). The roots $\lambda _ {j}$ are defined in (14.34). Consider separately the cases of real roots and complex roots.

Suppose that the roots are real, which occurs when $\alpha _ {1}^{2}+4 \alpha _ {2} \geq 0$. Then $\left\vert\lambda _ {j}\right\vert\lt1$ iff $\left\vert\alpha _ {1}\right\vert\lt2$ and

$$
    \frac{\alpha _ {1}+\sqrt{\alpha _ {1}^{2}+4 \alpha _ {2}}}{2}\lt1 \quad \text { and } \quad-1\lt\frac{\alpha _ {1}-\sqrt{\alpha _ {1}^{2}+4 \alpha _ {2}}}{2} .
$$

Equivalently, this holds iff

$$
    \alpha _ {1}^{2}+4 \alpha _ {2}\lt\left(2-\alpha _ {1}\right)^{2}=4-4 \alpha _ {1}+\alpha _ {1}^{2} \quad \text { and } \quad \alpha _ {1}^{2}+4 \alpha _ {2}\lt\left(2+\alpha _ {1}\right)^{2}=4+4 \alpha _ {1}+\alpha _ {1}^{2}
$$

or equivalently iff

$$
    \alpha _ {2}\lt1-\alpha _ {1} \quad \text { and } \quad \alpha _ {2}\lt1+\alpha _ {1}
$$

which are (14.35) and (14.36). $\alpha _ {1}^{2}+4 \alpha _ {2} \geq 0$ and $\left\vert\alpha _ {1}\right\vert\lt2$ imply $\alpha _ {2} \geq-\alpha _ {1}^{2} / 4 \geq-1$, which is (14.37).

Now suppose the roots are complex, which occurs when $\alpha _ {1}^{2}+4 \alpha _ {2}\lt0$. The squared modulus of the roots $\lambda _ {j}=\left(\alpha _ {1} \pm \sqrt{\alpha _ {1}^{2}+4 \alpha _ {2}}\right) / 2$ are

$$
    \left\vert\lambda _ {j}\right\vert^{2}=\left(\frac{\alpha _ {1}}{2}\right)^{2}-\left(\frac{\sqrt{\alpha _ {1}^{2}+4 \alpha _ {2}}}{2}\right)^{2}=-\alpha _ {2} .
$$

Thus the requirement $\left\vert\lambda _ {j}\right\vert\lt1$ is satisfied iff $\alpha _ {2}\gt-1$, which is (14.37). $\alpha _ {1}^{2}+4 \alpha _ {2}\lt0$ and $\alpha _ {2}\gt-1$ imply $\alpha _ {1}^{2}\lt$ $-4 \alpha _ {2}\lt4$, so $\left\vert\alpha _ {1}\right\vert\lt2 . \alpha _ {1}^{2}+4 \alpha _ {2}\lt0$ and $\left\vert\alpha _ {1}\right\vert\lt2$ imply $\alpha _ {1}+\alpha _ {2}\lt\alpha _ {1}-\alpha _ {1}^{2} / 4\lt1$ and $\alpha _ {2}-\alpha _ {1}\lt-\alpha _ {1}^{2} / 4-\alpha _ {1}\lt1$ which are (14.35) and (14.36).

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.22): Assume $(e _ t) _ {t \in ℤ}$ is strictly stationary and ergodic with $𝔼\vert e _ t\vert \lt \infty$. `Theorem 14.22` is the $p = 2$ specialization of `Theorem 14.23` and `Theorem 14.24` combined with the Schur-Cohn stability triangle equivalence: the polynomial $\alpha(z) = 1 - \alpha _ 1 z - \alpha _ 2 z^2$ ($\alpha _ 1, \alpha _ 2 \in ℝ$) is nonzero on the closed unit disk $\lbrace z \in ℂ : \vert z\vert \le 1\rbrace$ (equivalently, all eigenvalues of

$$
    𝑨 = \begin{pmatrix} \alpha _ 1 & \alpha _ 2 \cr 1 & 0 \end{pmatrix} ,
$$

i.e., roots of $P(\lambda) := \lambda^2 - \alpha _ 1\lambda - \alpha _ 2 = 0$, satisfy $\vert\lambda _ 1\vert \lt 1$ and $\vert\lambda _ 2\vert \lt 1$) *if and only if* (14.35)–(14.37) hold: $\alpha _ 1 + \alpha _ 2 \lt 1$, $\alpha _ 2 - \alpha _ 1 \lt 1$, and $\alpha _ 2 \gt -1$ (Hamilton (1994, Section 1.2)). *Complete proof of the Schur-Cohn triangle equivalence*: Notice that (14.35)–(14.37) may be written compactly as $P(1) = 1 - \alpha _ 1 - \alpha _ 2 \gt 0$, $P(-1) = 1 + \alpha _ 1 - \alpha _ 2 \gt 0$, and $\lambda _ 1\lambda _ 2 = -\alpha _ 2 \lt 1$ (along with $\vert\alpha _ 1\vert \lt 1 - \alpha _ 2 \lt 2$, so the midpoint $\frac{\alpha _ 1}{2} \in (-1, 1){}$). ($\Rightarrow$) Suppose $\vert\lambda _ 1\vert \lt 1$ and $\vert\lambda _ 2\vert \lt 1$. Then $-\alpha _ 2 = \lambda _ 1\lambda _ 2$: whether $\lambda _ 1, \lambda _ 2$ are real or complex conjugates ($\lambda _ 2 = \bar{\lambda} _ 1$), $\vert\alpha _ 2\vert = \vert\lambda _ 1\vert\vert\lambda _ 2\vert \lt 1$, so $\alpha _ 2 \gt -1$ (14.37). Also $P(1) = (1 - \lambda _ 1)(1 - \lambda _ 2)$: if $\lambda _ 1, \lambda _ 2 \in (-1, 1)$ are real, $(1 - \lambda _ 1)(1 - \lambda _ 2) \gt 0$ and $P(-1) = (-1 - \lambda _ 1)(-1 - \lambda _ 2) = (1 + \lambda _ 1)(1 + \lambda _ 2) \gt 0$; if $\lambda _ 2 = \bar{\lambda} _ 1$, $P(1) = \vert1 - \lambda _ 1\vert^2 \gt 0$ and $P(-1) = \vert1 + \lambda _ 1\vert^2 \gt 0$, establishing (14.35) $\alpha _ 1 + \alpha _ 2 \lt 1$ and (14.36) $\alpha _ 2 - \alpha _ 1 \lt 1$. ($\Leftarrow$) Conversely, assume $P(1) \gt 0$, $P(-1) \gt 0$, and $-\alpha _ 2 \lt 1$. Adding $P(1) \gt 0$ and $P(-1) \gt 0$ gives $2(1 - \alpha _ 2) \gt 0$, so $\alpha _ 2 \lt 1$; combined with $\alpha _ 2 \gt -1$, we have $\vert\alpha _ 2\vert \lt 1$. Subtracting/comparing gives $\vert\alpha _ 1\vert \lt 1 - \alpha _ 2 \lt 2$, so the vertex of the upward-opening parabola $P(\lambda)$ lies at $\lambda _ \ast := \alpha _ 1/2 \in (-1, 1)$. Case 1 ($\Delta = \alpha _ 1^2 + 4\alpha _ 2 \lt 0$): $\lambda _ 1, \lambda _ 2 = \bar{\lambda} _ 1$ are complex conjugates, so $\vert\lambda _ 1\vert^2 = \vert\lambda _ 2\vert^2 = \lambda _ 1\lambda _ 2 = -\alpha _ 2 \lt 1$, giving $\vert\lambda _ 1\vert = \vert\lambda _ 2\vert \lt 1$. Case 2 (${\Delta \ge 0}$): $\lambda _ 1 \le \lambda _ 2$ are real roots of the convex quadratic $P(\lambda)$ whose vertex $\lambda _ \ast \in (-1, 1)$ satisfies $P(\lambda _ \ast) = -\Delta/4 \le 0$ while $P(-1) \gt 0$ and $P(1) \gt 0$; by the Intermediate Value Theorem and strict monotonicity away from $\lambda _ \ast$, both real roots must lie strictly inside $(-1, 1)$! Uniqueness and causal representation then follow directly from `Theorem 14.24`.

**Note.** Sufficiency of &#124;lambda_j&#124; < 1 via the companion VAR(1) system (14.33) and Theorem 15.6 is established in Section 14.24; the proof in Section 14.47 verifies the equivalence of &#124;lambda_j&#124; < 1 with (14.35)-(14.37). Section 14.24 Second-Order Autoregressive Process. Source passage: Ch_14/Ch_14.md, lines 1070-1070; proof lines 2540-2568; manuscript p. 473.

**Note (references).** (1) Hamilton, James D. (1994) *Time Series Analysis*, Princeton University Press. · [DOI 10.1515/9780691218632](https://doi.org/10.1515/9780691218632)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch14/AR2Stability.lean#L100-L122)
