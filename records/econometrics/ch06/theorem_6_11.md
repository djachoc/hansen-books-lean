[Econometrics: records](../README.md) / [`ch06`](README.md)

### Theorem 6.11

**Depends on:** Definition (6.7 little o in probability), Definition (6.7 big O in probability)

**Regime.** Random vectors with a moment of positive order δ satisfying the stated deterministic big O or little o rate.

**Delivers.** A stochastic big O or little o bound at the corresponding rate raised to the power 1/δ.

**Statement.**
**Theorem 6.11** If $Z _ {n}$ is a random vector which satisfies $𝔼\left\Vert Z _ {n}\right\Vert^{\delta}=O\left(a _ {n}\right)$ for some sequence $a _ {n}$ and ${\delta\gt0}$, then $Z _ {n}=O _ {p}\left(a _ {n}^{1 / \delta}\right)$. Similarly, $𝔼\left\Vert Z _ {n}\right\Vert^{\delta}=o\left(a _ {n}\right)$ implies $Z _ {n}=o _ {p}\left(a _ {n}^{1 / \delta}\right)$.

**Proof.** Not proved in source. The book says (Section 6.1): "Asymptotic theory is covered in detail in Chapters 7-9 of *Probability and Statistics for Economists*."

**Note (addendum).** Mathematical completion (positivity guard and omitted Markov-inequality proof): Let $(Z _ {n}) _ {n \ge 1}$ be Borel-measurable $ℝ^{k}$-valued random vectors ($k \ge 1$), ${\delta \gt 0}$, and $(a _ {n}) _ {n \ge 1}$ a deterministic real sequence satisfying $a _ {n} \gt 0$ for all $n \ge 1$ (or for all $n \ge N _ {0}$) so that $a _ {n}^{1/\delta} \gt 0$ and $a _ {n}^{-1/\delta} \gt 0$ are well-defined real powers for arbitrary ${\delta \gt 0}$ (where deterministic $x _ {n} = O(a _ {n})$ means $\limsup _ {n \to \infty} a _ {n}^{-1}\vert x _ {n}\vert \lt \infty$ and $x _ {n} = o(a _ {n})$ means $\lim _ {n \to \infty} a _ {n}^{-1}x _ {n} = 0$, as in `hansen_2022_probabilitystatistics :: Definition (8.14 deterministic order symbols)`; note that ${\delta \gt 0}$ cannot be relaxed to $\delta = 0$, where $𝔼\Vert Z _ {n}\Vert^{0} = 1$ gives no tail bound and $1/\delta$ is undefined). For any $t \gt 0$, strict monotonicity of $u \mapsto u^{\delta}$ on $[0, \infty)$ gives $\mathbb{1}\lbrace\Vert Z _ {n}\Vert \gt t\rbrace = \mathbb{1}\lbrace\Vert Z _ {n}\Vert^{\delta} \gt t^{\delta}\rbrace \le t^{-\delta}\Vert Z _ {n}\Vert^{\delta}$, whence taking expectations yields Markov's bound $ℙ[\Vert Z _ {n}\Vert \gt t] \le t^{-\delta}𝔼\Vert Z _ {n}\Vert^{\delta}$ (`hansen_2022_probabilitystatistics :: Theorem 7.3`). (1) *Big-*$O$ *claim* (`hansen_2022_probabilitystatistics :: Theorem 8.12`): If $𝔼\Vert Z _ {n}\Vert^{\delta} = O(a _ {n})$, there exist $C \in (0, \infty)$ and $N _ {0} \in ℕ$ such that $a _ {n} \gt 0$ and $𝔼\Vert Z _ {n}\Vert^{\delta} \le Ca _ {n}$ for all $n \ge N _ {0}$. Given ${\epsilon \gt 0}$, set $M _ {\epsilon} := (C/\epsilon)^{1/\delta} \gt 0$; for $n \ge N _ {0}$, Markov's bound at $t = M _ {\epsilon}a _ {n}^{1/\delta} \gt 0$ gives $ℙ[\Vert a _ {n}^{-1/\delta}Z _ {n}\Vert \gt M _ {\epsilon}] = ℙ[\Vert Z _ {n}\Vert \gt M _ {\epsilon}a _ {n}^{1/\delta}] \le (M _ {\epsilon}^{\delta}a _ {n})^{-1}𝔼\Vert Z _ {n}\Vert^{\delta} \le \epsilon$, so $\limsup _ {n \to \infty} ℙ[\Vert a _ {n}^{-1/\delta}Z _ {n}\Vert \gt M _ {\epsilon}] \le \epsilon$ and $Z _ {n} = O _ {p}(a _ {n}^{1/\delta})$. (2) *Little-*$o$ *claim*: If $𝔼\Vert Z _ {n}\Vert^{\delta} = o(a _ {n})$, then for any ${\eta \gt 0}$ and $n \ge N _ {0}$, Markov's bound at $t = \eta a _ {n}^{1/\delta} \gt 0$ gives $0 \le ℙ[\Vert a _ {n}^{-1/\delta}Z _ {n}\Vert \gt \eta] \le \eta^{-\delta}a _ {n}^{-1}𝔼\Vert Z _ {n}\Vert^{\delta} \to 0$, proving $Z _ {n} = o _ {p}(a _ {n}^{1/\delta})$.

**Note.** Section 6.7 Stochastic Order Symbols. Source passage: Ch_06/Ch_06.md, lines 162-162; manuscript p. 160.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L498-L513)
