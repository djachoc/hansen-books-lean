[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.14 scaled Student t variance)

**Depends on:** Definition (3.14 scaled Student t distribution)

**Regime.** One scaled Student $t$ variable with scale $v$. Section 3.14 gives $r\gt2$ for the existence of the Student variance.

**Delivers.** Variance in the scaled parameterization.

**Statement.**
The variance of the scaled student $t$ is $v r /(r-2)$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of scaled Student $t$ moments): Requires $v \gt 0$ together with $r \gt 1$ for a finite mean and $r \gt 2$ for a finite variance (for $0 \lt r \le 1$, $𝔼[X]$ is undefined as $\infty - \infty$, and for $1 \lt r \le 2$, $\mathop{\mathrm{var}}\nolimits[X] = +\infty$). Representing $X = \sqrt{v}\thinspace T$ with $T \sim t _ {r}$ as in `Definition (3.14 scaled Student t distribution)`, `Result (3.14 Student t moments)` and Gupta and Nagar (1999, Theorem 4.3.1) give $𝔼[X] = \sqrt{v}\thinspace 𝔼[T] = 0$ for $r \gt 1$ and $\mathop{\mathrm{var}}\nolimits[X] = (\sqrt{v})^{2}\mathop{\mathrm{var}}\nolimits[T] = \frac{vr}{r-2}$ for $r \gt 2$ (converging to $v$ as $r \to \infty$, while $M _ {X}(t) = +\infty$ for all $t \ne 0$; cf. `Example (11.8 scaled student t)`).

**Note.** Section 3.14 Student t Distribution. Source passage: Ch_03/Ch_03.md, lines 341-341; manuscript p. 62.

**Note (references).** (1) Gupta, A. K. and Nagar, D. K. (1999, copyright 2000). Matrix Variate Distributions. Monographs and Surveys in Pure and Applied Mathematics 104. Chapman & Hall/CRC. · ISBN 1-58488-046-5

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L561-L574). Also: [`scaledStudentT_eq_withDensity`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L597-L639), [`result_3_14_scaled_student_t_variance_density`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L641-L648), [`result_3_14_scaled_student_t_variance_measure`](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L587-L595)
