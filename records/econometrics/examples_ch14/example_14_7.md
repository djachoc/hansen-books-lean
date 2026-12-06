[Econometrics: records](../README.md) / [`examples_ch14`](README.md)

### Example 14.7

**Depends on:** Definition 14.2

**Statement.**
**Example 14.7** $Y _ {t}=\sqrt{t} e _ {t}$.

**Note (addendum).** Mathematical completion: Well-posedness of real-valued $Y _ t = \sqrt{t} e _ t$ restricts the time index to $t \in ℕ _ 0$ (or $t \in ℕ$), and non-stationarity additionally requires non-degeneracy $ℙ(e _ 0 = 0) \lt 1$ (if $e _ t = 0$ $ℙ$-a.s., then $Y _ t = 0$ $ℙ$-a.s. is stationary). Whenever $ℙ(e _ 0 = 0) \lt 1$, choose $c \gt 0$ such that $p(r) := ℙ(\vert e _ 0\vert \le r)$ satisfies $p(c/\sqrt{t}) \to p(0) = ℙ(e _ 0 = 0) \lt p(c)$ as $t \to \infty$, so $ℙ(\vert Y _ t\vert \le c) = ℙ(\vert e _ t\vert \le c/\sqrt{t}) = p(c/\sqrt{t})$ depends on $t$ (and if $0 \lt \mathop{\mathrm{var}}\nolimits[e _ t] = \sigma^2 \lt \infty$, $\mathop{\mathrm{var}}\nolimits[Y _ t] = t\sigma^2$ grows linearly in $t$), violating both `Definition 14.2` and `Definition 14.1`.

**Note.** Illustrates a non-stationary scalar process under the standing section assumption that e_t is i.i.d. with E[e_t] = 0. Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 149-149; manuscript p. 449.
