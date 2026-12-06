[Probability and Statistics: records](../README.md) / [`ch09`](README.md)

### Result (9.2 moment and variance bounds imply Lyapunov's condition)

**Depends on:** Definition (9.2 Lyapunov's condition), Result (9.2 Lyapunov condition implies the CLT)

**Regime.** Independent rows of length n with a uniform moment of order 2 + delta and a strictly positive lower limit for average variance.

**Delivers.** Lyapunov’s condition and the heterogeneous central limit theorem.

**Statement.**
Lyapunov's condition is still awkward to interpret. A still simpler condition is a uniform moment bound: For some ${\delta\gt0}$

$$
    \sup _ {n, i} 𝔼\left\vert X _ {n i}\right\vert^{2+\delta}\lt\infty . \qquad (9.3)
$$

This is typically combined with the lower variance bound

$$
    \liminf _ {n \rightarrow \infty} \frac{\bar{\sigma} _ {n}^{2}}{n}\gt0 . \qquad (9.4)
$$

These bounds together imply Lyapunov's condition.

**Referenced equations:**

$$
    \lim _ {n \rightarrow \infty} \frac{1}{\bar{\sigma} _ {n}^{2+\delta}} \sum _ {i=1}^{n} 𝔼\left\vert X _ {n i}\right\vert^{2+\delta}=0 . \qquad (9.2)
$$

**Proof.**
To see this, (9.3) and (9.4) imply there is some $C\lt\infty$ such that $\sup _ {n, i} 𝔼\left[\left\vert X _ {n i}\right\vert^{2+\delta}\right] \leq C$ and $\liminf _ {n \rightarrow \infty} n^{-1} \bar{\sigma} _ {n}^{2} \geq C^{-1}$. Without loss of generality assume $\mu _ {n i}=0$. Then the left side of (9.2) is bounded by

$$
    \lim _ {n \rightarrow \infty} \frac{C^{2+\delta / 2}}{n^{\delta / 2}}=0 .
$$

Lyapunov's condition holds and hence the CLT.

**Note (addendum).** Mathematical completion: Two steps in the printed proof require justification (cf. Davidson (1994, Theorem 23.12)): (1) *Centering preserves (9.3)*: Because (9.3) bounds uncentered moments $\sup _ {n,i} 𝔼\vert X _ {ni}\vert^{2+\delta} =: B \lt \infty$, one cannot assume $\mu _ {ni} := 𝔼[X _ {ni}] = 0$ without checking that $Y _ {ni} := X _ {ni} - \mu _ {ni}$ still satisfies a uniform $(2 + \delta)$-moment bound. By Minkowski's inequality (Theorem 4.16) and Lyapunov's inequality (Theorem 2.11), $(𝔼\vert Y _ {ni}\vert^{2+\delta})^{1/(2+\delta)} \le (𝔼\vert X _ {ni}\vert^{2+\delta})^{1/(2+\delta)} + \vert\mu _ {ni}\vert \le 2(𝔼\vert X _ {ni}\vert^{2+\delta})^{1/(2+\delta)} \le 2B^{1/(2+\delta)}$, so $\sup _ {n,i} 𝔼\vert Y _ {ni}\vert^{2+\delta} \le 2^{2+\delta}B \lt \infty$, while $\mathop{\mathrm{var}}\nolimits[Y _ {ni}] = \mathop{\mathrm{var}}\nolimits[X _ {ni}] = \sigma _ {ni}^{2}$ (Theorem 2.7). (2) *Finite-*$n$ *variance bound and squeeze*: Letting $\eta := \frac{1}{2}\liminf _ {n \to \infty} n^{-1}\bar{\sigma} _ {n}^{2} \gt 0$ from (9.4), there exists $N \in ℕ$ such that $n^{-1}\bar{\sigma} _ {n}^{2} \ge \eta \gt 0$ (hence $\bar{\sigma} _ {n}^{2} \ge n\eta \gt 0$) for all $n \ge N$. Setting $C := \max(2^{2+\delta}B, \eta^{-1}, 1)$, for every $n \ge N$ we have $0 \le \bar{\sigma} _ {n}^{-(2+\delta)}\sum _ {i=1}^{n} 𝔼\vert Y _ {ni}\vert^{2+\delta} \le (nC^{-1})^{-(1+\delta/2)}(nC) = C^{2+\delta/2}n^{-\delta/2} \to 0$ as $n \to \infty$ (for general row lengths $r _ {n}$, the same bound gives $C^{2+\delta/2}r _ {n}^{-\delta/2} \to 0$ provided $r _ {n} \to \infty$ and $\liminf _ {n \to \infty} r _ {n}^{-1}\bar{\sigma} _ {n}^{2} \gt 0$).

**Note.** The paragraph after the claim bounds the normalized moment sum by a constant times a negative power of n. Section 9.2 Heterogeneous Central Limit Theory. Source passage: Ch_09/Ch_09.md, lines 54-66; proof lines 67-73; manuscript p. 180.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L514-L595). Also: [`result_9_2_moment_variance_bounds_imply_rowLength`](../../../lean/Hansen_PSE/Ch09/LindebergAndMultivariate.lean#L597-L736)
