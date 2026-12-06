[Econometrics: records](../README.md) / [`ch29`](README.md)

### Result (29.4 p-norm additivity)

**Depends on:** Definition (29.4 vector p-norms and 0-norm)

**Regime.** Deterministic; partitioned real vector and p >= 1.

**Delivers.** Additivity of p-th powers of the p-norm across subvectors.

**Statement.**
The p-norm satisfies the following additivity property. If $a=\left(a _ {0}, a _ {1}\right)$ then

$$
    \Vert a\Vert _ {p}^{p}=\left\Vert a _ {0}\right\Vert _ {p}^{p}+\left\Vert a _ {1}\right\Vert _ {p}^{p} .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $\ell _ {p}^{p}$ block additivity): Assume integers $k _ {0}, k _ {1} \ge 0$ with $k = k _ {0} + k _ {1} \ge 1$, subvectors $a _ {0} = (a _ {1}, \dots, a _ {k _ {0}})^{\prime} \in ℝ^{k _ {0}}$ and $a _ {1} = (a _ {k _ {0}+1}, \dots, a _ {k})^{\prime} \in ℝ^{k _ {1}}$ (interpreting an empty sum as ${0}$), concatenated vector $a = (a _ {0}^{\prime}, a _ {1}^{\prime})^{\prime} \in ℝ^{k}$, and finite exponent $1 \le p \lt \infty$ (more generally any $0 \lt p \lt \infty$). Splitting the finite index set $\lbrace1, \dots, k\rbrace = \lbrace1, \dots, k _ {0}\rbrace \sqcup \lbrace k _ {0} + 1, \dots, k\rbrace$ (`Fin.sum_univ_add` in `Mathlib`) yields $\Vert a\Vert _ {p}^{p} = \sum _ {j=1}^{k} \vert a _ {j}\vert^{p} = \sum _ {j=1}^{k _ {0}} \vert a _ {j}\vert^{p} + \sum _ {j=k _ {0}+1}^{k} \vert a _ {j}\vert^{p} = \Vert a _ {0}\Vert _ {p}^{p} + \Vert a _ {1}\Vert _ {p}^{p}$. Disjoint block additivity also holds for the counting functional $\Vert a\Vert _ {0} = \Vert a _ {0}\Vert _ {0} + \Vert a _ {1}\Vert _ {0}$, whereas at $p = \infty$ it is replaced by $\Vert a\Vert _ {\infty} = \max\lbrace\Vert a _ {0}\Vert _ {\infty}, \Vert a _ {1}\Vert _ {\infty}\rbrace$; moreover, for $1 \lt p \lt \infty$, $\Vert a\Vert _ {p} = (\Vert a _ {0}\Vert _ {p}^{p} + \Vert a _ {1}\Vert _ {p}^{p})^{1/p} \lt \Vert a _ {0}\Vert _ {p} + \Vert a _ {1}\Vert _ {p}$ whenever $a _ {0} \ne 0$ and $a _ {1} \ne 0$, so $p = 1$ is the unique norm exponent delivering norm-level block separability $\Vert a\Vert _ {1} = \Vert a _ {0}\Vert _ {1} + \Vert a _ {1}\Vert _ {1}$ (used in (29.32) of `Theorem 29.3`).

**Note.** Section 29.4 p-norms. Source passage: Ch_29/Ch_29.md, lines 72-76; manuscript p. 924.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch29/VectorNorms.lean#L12-L19)
