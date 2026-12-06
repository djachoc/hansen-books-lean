[Econometrics: records](../README.md) / [`examples_ch14`](README.md)

### Example 14.8

**Depends on:** Definition 14.2

**Statement.**
**Example 14.8** $Y _ {t}=e _ {t}+t^{-1 / 2} e _ {t-1}$.

**Note (addendum).** Mathematical completion: Well-posedness of $Y _ t = e _ t + t^{-1/2}e _ {t-1}$ requires restricting $t$ to positive integers $t \in ℕ = \lbrace1, 2, \dots\rbrace$, and non-stationarity requires non-degeneracy $ℙ(e _ 0 = 0) \lt 1$ (otherwise $Y _ t \equiv 0$ $ℙ$-a.s. is stationary). Under i.i.d. $e _ t$ with $ℙ(e _ 0 = 0) \lt 1$, let $\varphi(s) := 𝔼[e^{is e _ 0}]$ be the characteristic function of $e _ 0$; if $Y _ t$ were strictly stationary on $ℕ$, then $\vert\varphi(s/t^{1/2})\vert\vert\varphi(s)\vert = \vert 𝔼[e^{is Y _ t}]\vert = \vert\varphi(s)\vert^2$ for all $t \ge 1$ and $s \in ℝ$, and choosing $s \ne 0$ near ${0}$ where $0 \lt \vert\varphi(s)\vert \lt 1$ (valid since $e _ 0$ is non-degenerate; Billingsley (1995, Theorem 26.2) / Lukacs characteristic-function modulus bound) while letting $t \to \infty$ gives $\vert\varphi(s)\vert = \vert\varphi(s)\vert^2$, a contradiction (and when $0 \lt \mathop{\mathrm{var}}\nolimits[e _ t] = \sigma^2 \lt \infty$, $\mathop{\mathrm{var}}\nolimits[Y _ t] = (1 + t^{-1})\sigma^2$ and $\mathop{\mathrm{cov}}\nolimits(Y _ t, Y _ {t-1}) = t^{-1/2}\sigma^2$ depend on $t$, although $Y _ t$ is *asymptotically* stationary as $t \to \infty$).

**Note.** Illustrates a non-stationary scalar process under the standing section assumption that e_t is i.i.d. with E[e_t] = 0. Section 14.4 Stationarity. Source passage: Ch_14/Ch_14.md, lines 151-151; manuscript p. 449.

**Note (references).** (1) Billingsley, Patrick (1995): *Probability and Measure*, Third Edition, New York: Wiley. · [ISBN 0-471-00710-2](https://openlibrary.org/isbn/0471007102)
