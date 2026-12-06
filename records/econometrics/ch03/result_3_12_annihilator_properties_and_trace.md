[Econometrics: records](../README.md) / [`ch03`](README.md)

### Result (3.12 annihilator properties and trace)

**Depends on:** Definition (3.12 annihilator matrix), Theorem 3.3, Exercise 3.9

**Regime.** Deterministic least squares with the projection onto k linearly independent regressor columns.

**Delivers.** Symmetry, idempotence and rank and trace equal to n minus k for the annihilator.

**Statement.**
The annihilator matrix $𝑴$ has similar properties with $𝑷$, including that $𝑴$ is symmetric $\left(𝑴^{\prime}=𝑴\right)$ and idempotent $(𝑴 𝑴=𝑴)$. It is thus a projection matrix. Similarly to Theorem 3.3.3 we can calculate

$$
    \mathop{\mathrm{tr}}\nolimits 𝑴=n-k . \qquad (3.22)
$$

(See Exercise 3.9.) One implication is that the rank of $𝑴$ is $n-k$.

**Proof.** Not proved in source. The book says: "(See Exercise 3.9.)"

**Note (addendum).** Mathematical completion (omitted proof of annihilator symmetry, idempotence, trace, spectrum, and rank): Assume $n \ge k \ge 1$ and $𝑿 \in ℝ^{n \times k}$ with $\mathop{\mathrm{rank}}\nolimits(𝑿) = k$. Using `Theorem 3.3` ($𝑷^{\prime} = 𝑷$, $𝑷^{2} = 𝑷$, $\mathop{\mathrm{tr}}\nolimits 𝑷 = k$): (1) *Symmetry*: $𝑴^{\prime} = (𝑰 _ {n} - 𝑷)^{\prime} = 𝑰 _ {n}^{\prime} - 𝑷^{\prime} = 𝑰 _ {n} - 𝑷 = 𝑴$; (2) *Mutual orthogonality and idempotence*: $𝑷𝑴 = 𝑷(𝑰 _ {n} - 𝑷) = 𝑷 - 𝑷^{2} = 𝟎 _ {n \times n} = 𝑴𝑷$, so $𝑴𝑴 = (𝑰 _ {n} - 𝑷)(𝑰 _ {n} - 𝑷) = 𝑰 _ {n} - 2𝑷 + 𝑷^{2} = 𝑰 _ {n} - 𝑷 = 𝑴$; (3) *Trace*: by linearity of trace (`Definition (A.5 trace)`), $\mathop{\mathrm{tr}}\nolimits(𝑴) = \mathop{\mathrm{tr}}\nolimits(𝑰 _ {n}) - \mathop{\mathrm{tr}}\nolimits(𝑷) = n - k$, proving (3.22); (4) *Eigenvalues, positive semi-definiteness, and rank*: since $𝑴$ is real symmetric and idempotent, `Result (A.11 spectral decomposition and trace of symmetric idempotent matrices)` (Magnus and Neudecker (2019, Theorem 1.21)) implies $𝑴 \ge 0$, every eigenvalue of $𝑴$ lies in ${\lbrace0, 1\rbrace}$, and $\mathop{\mathrm{rank}}\nolimits(𝑴) = \mathop{\mathrm{tr}}\nolimits(𝑴) = n - k$ (with $n - k$ eigenvalues equal to ${1}$ and $k$ equal to ${0}$; at $n = k$, $𝑴 = 𝟎 _ {n \times n}$ has rank ${0}$). Geometrically, $𝑴v = v \iff 𝑷v = 𝟎 _ {n} \iff 𝑿^{\prime}v = 𝟎 _ {k}$ (since $𝑷v = 𝟎 _ {n} \implies 𝑿^{\prime}v = 𝑿^{\prime}𝑷v = 𝟎 _ {k}$), so $𝑴$ is the orthogonal projector onto $\mathop{\mathrm{col}}\nolimits(𝑿)^{\perp} = \ker(𝑿^{\prime})$ (Horn and Johnson (2012, Section 0.6.6)).

**Note.** The book defers the trace calculation to Exercise 3.9, which is marked UNVERIFIED (an exercise posed without a solution). The section states symmetry and idempotence and draws the rank implication. Section 3.12 Annihilator Matrix. Source passage: Ch_03/Ch_03.md, lines 637-643; manuscript p. 75.

**Note (references).** (1) Horn, R. A. and C. R. Johnson (2012, copyright 2013). Matrix Analysis. 2nd ed. Cambridge University Press. · [DOI 10.1017/CBO9781139020411](https://doi.org/10.1017/CBO9781139020411) · ISBN 978-0-521-83940-2 (2) Magnus, Jan R., and H. Neudecker (2019): *Matrix Differential Calculus with Applications in Statistics and Econometrics*, Third Edition, Wiley. · [DOI 10.1002/9781119541219](https://doi.org/10.1002/9781119541219)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch03/LeastSquaresAlgebra.lean#L684-L707)
