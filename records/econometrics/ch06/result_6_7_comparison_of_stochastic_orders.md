[Econometrics: records](../README.md) / [`ch06`](README.md)

### Result (6.7 comparison of stochastic orders)

**Depends on:** Definition (6.7 little o in probability), Definition (6.7 big O in probability)

**Regime.** Sequences of random variables with deterministic rates. For the change of rate, aₙ/bₙ tends to zero. No moment condition.

**Delivers.** Stochastic small o of one implies stochastic big O of one, and a larger comparison rate converts big O into small o.

**Statement.**
$O _ {p}(1)$ is weaker than $o _ {p}(1)$ in the sense that $Z _ {n}=o _ {p}(1)$ implies $Z _ {n}=O _ {p}(1)$ but not the reverse. However, if $Z _ {n}=O _ {p}\left(a _ {n}\right)$ then $Z _ {n}=o _ {p}\left(b _ {n}\right)$ for any $b _ {n}$ such that $a _ {n} / b _ {n} \rightarrow 0$.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (rate guards and omitted proofs): Let $(Z _ {n}) _ {n \ge 1}$ take values in $ℝ^{k}$ ($k \ge 1$, with norm $\Vert Z _ {n}\Vert$), and in the rate-change assertion assume the deterministic sequences satisfy $a _ {n} \ne 0$ and $b _ {n} \ne 0$ for all sufficiently large $n$ so that $a _ {n}^{-1}Z _ {n}$, $b _ {n}^{-1}Z _ {n}$, and $a _ {n}/b _ {n}$ are well-defined (cf. `hansen_2022_probabilitystatistics :: Result (8.14 comparison of stochastic orders)`). (1) $Z _ {n} = o _ {p}(1) \implies Z _ {n} = O _ {p}(1)$: If $\lim _ {n \to \infty} ℙ[\Vert Z _ {n}\Vert \gt \delta] = 0$ for all ${\delta \gt 0}$, then for any ${\epsilon \gt 0}$ setting $M _ {\epsilon} := 1$ gives $\limsup _ {n \to \infty} ℙ[\Vert Z _ {n}\Vert \gt M _ {\epsilon}] = \lim _ {n \to \infty} ℙ[\Vert Z _ {n}\Vert \gt 1] = 0 \le \epsilon$. (2) *Failure of converse*: Deterministic $Z _ {n} \equiv 1$ satisfies $ℙ[\vert Z _ {n}\vert \gt 1] = 0$ ($Z _ {n} = O _ {p}(1){}$), yet $ℙ[\vert Z _ {n}\vert \gt 1/2] = 1 \not\to 0$ ($Z _ {n} \ne o _ {p}(1){}$). (3) $Z _ {n} = O _ {p}(a _ {n})$ *and* $a _ {n}/b _ {n} \to 0 \implies Z _ {n} = o _ {p}(b _ {n})$: Fix ${\delta \gt 0}$ and ${\epsilon \gt 0}$. Choose $M _ {\epsilon} \in (0, \infty)$ such that $\limsup _ {n \to \infty} ℙ[\Vert a _ {n}^{-1}Z _ {n}\Vert \gt M _ {\epsilon}] \le \epsilon$, and choose $N \in ℕ$ such that $a _ {n} \ne 0$, $b _ {n} \ne 0$, and $M _ {\epsilon}\vert a _ {n}/b _ {n}\vert \le \delta$ for all $n \ge N$. Then for all $n \ge N$, $\lbrace\Vert b _ {n}^{-1}Z _ {n}\Vert \gt \delta\rbrace = \lbrace\vert a _ {n}/b _ {n}\vert\thinspace\Vert a _ {n}^{-1}Z _ {n}\Vert \gt \delta\rbrace \subseteq \lbrace\Vert a _ {n}^{-1}Z _ {n}\Vert \gt M _ {\epsilon}\rbrace$, so $\limsup _ {n \to \infty} ℙ[\Vert b _ {n}^{-1}Z _ {n}\Vert \gt \delta] \le \epsilon$; since ${\epsilon \gt 0}$ is arbitrary, $\lim _ {n \to \infty} ℙ[\Vert b _ {n}^{-1}Z _ {n}\Vert \gt \delta] = 0$ for every ${\delta \gt 0}$, proving $Z _ {n} = o _ {p}(b _ {n})$.

**Note.** Section 6.7 Stochastic Order Symbols. Source passage: Ch_06/Ch_06.md, lines 158-158; manuscript p. 160.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L461-L474). Also: [`result_6_7_comparison_stochastic_orders_ne`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L476-L487), [`result_6_7_comparison_stochastic_orders_converse_false`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L489-L496)
