[Econometrics: records](../README.md) / [`examples_ch14`](README.md)

### Example 14.9

**Depends on:** Definition 14.2

**Statement.**
**Example 14.9** $Y _ {t}=Y _ {t-1}+e _ {t}$ with $Y _ {0}=0$.

**Note (addendum).** Mathematical completion: Recursively unrolling $Y _ t = Y _ {t-1} + e _ t$ for $t \ge 1$ from $Y _ 0 = 0$ yields the partial-sum process $Y _ t = \sum _ {j=1}^t e _ j$ on $t \in ℕ _ 0$. Non-stationarity requires non-degeneracy $ℙ(e _ 1 = 0) \lt 1$ (if $e _ t = 0$ $ℙ$-a.s., $Y _ t \equiv 0$ is stationary): whenever $ℙ(e _ 1 = 0) \lt 1$, $Y _ 0 = 0$ is degenerate whereas $Y _ 1 = e _ 1$ is non-degenerate, so $Y _ 0 \stackrel{d}{\ne} Y _ 1$ (and on $t \ge 1$, $\vert 𝔼[e^{is Y _ t}]\vert = \vert 𝔼[e^{is e _ 1}]\vert^t$ varies strictly with $t$ for small $s \ne 0$; if $0 \lt \mathop{\mathrm{var}}\nolimits[e _ t] = \sigma^2 \lt \infty$, $\mathop{\mathrm{var}}\nolimits[Y _ t] = t\sigma^2$ diverges as $t \to \infty$).

**Note.** Illustrates a non-stationary scalar process under the standing section assumption that e_t is i.i.d. with E[e_t] = 0. Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 153-153; manuscript p. 449.
