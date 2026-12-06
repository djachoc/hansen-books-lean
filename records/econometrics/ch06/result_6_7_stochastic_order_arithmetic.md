[Econometrics: records](../README.md) / [`ch06`](README.md)

### Result (6.7 stochastic order arithmetic)

**Depends on:** Definition (6.7 little o in probability), Definition (6.7 big O in probability), Theorem 6.6

**Regime.** Random sequences of the indicated stochastic orders. No moment condition.

**Delivers.** Six order rules for sums and products of terms that vanish in probability or are bounded in probability.

**Statement.**

$$
    \begin{aligned}
    o _ {p}(1)+o _ {p}(1) & =o _ {p}(1) \cr
    o _ {p}(1)+O _ {p}(1) & =O _ {p}(1) \cr
    O _ {p}(1)+O _ {p}(1) & =O _ {p}(1) \cr
    o _ {p}(1) o _ {p}(1) & =o _ {p}(1) \cr
    o _ {p}(1) O _ {p}(1) & =o _ {p}(1) \cr
    O _ {p}(1) O _ {p}(1) & =O _ {p}(1) .
    \end{aligned}
$$

**Proof.** Not proved in source. The book says: "There are many simple rules for manipulating $o _ {p}(1)$ and $O _ {p}(1)$ sequences which can be deduced from the continuous mapping theorem."

**Note (addendum).** Mathematical completion (valid union-bound proofs of all six rules): Assume for each $n \ge 1$ that the paired random sequences $X _ {n}, Y _ {n}$ live on a common probability space $(\Omega _ {n}, ℱ _ {n}, ℙ _ {n})$ with conformable dimensions and submultiplicative norms ($\Vert X _ {n} + Y _ {n}\Vert \le \Vert X _ {n}\Vert + \Vert Y _ {n}\Vert$, $\Vert X _ {n}Y _ {n}\Vert \le \Vert X _ {n}\Vert\thinspace\Vert Y _ {n}\Vert$). Contrary to the preceding prose remark, the four rules involving $O _ {p}(1)$ cannot be deduced directly from `Theorem 6.6` or `Theorem 6.7` because an $O _ {p}(1)$ sequence need not converge in probability or in distribution (e.g., $Y _ {n} = (-1)^{n}$). Instead, all six follow directly from union bounds (cf. `hansen_2022_probabilitystatistics :: Result (8.14 sums and products of stochastic orders)`): (1) *Sums and products of* $O _ {p}(1)$: Given $X _ {n} = O _ {p}(1)$, $Y _ {n} = O _ {p}(1)$, and ${\epsilon \gt 0}$, pick $M _ {1}, M _ {2} \in (0, \infty)$ with $\limsup _ {n \to \infty} ℙ[\Vert X _ {n}\Vert \gt M _ {1}] \le \epsilon/2$ and $\limsup _ {n \to \infty} ℙ[\Vert Y _ {n}\Vert \gt M _ {2}] \le \epsilon/2$; since $\lbrace\Vert X _ {n} + Y _ {n}\Vert \gt M _ {1} + M _ {2}\rbrace$ and $\lbrace\Vert X _ {n}Y _ {n}\Vert \gt M _ {1}M _ {2}\rbrace$ are subsets of $\lbrace\Vert X _ {n}\Vert \gt M _ {1}\rbrace \cup \lbrace\Vert Y _ {n}\Vert \gt M _ {2}\rbrace$, subadditivity gives $\limsup _ {n \to \infty} ℙ[\Vert X _ {n} + Y _ {n}\Vert \gt M _ {1} + M _ {2}] \le \epsilon$ and $\limsup _ {n \to \infty} ℙ[\Vert X _ {n}Y _ {n}\Vert \gt M _ {1}M _ {2}] \le \epsilon$, proving $O _ {p}(1) + O _ {p}(1) = O _ {p}(1)$ and $O _ {p}(1)O _ {p}(1) = O _ {p}(1)$. (2) $o _ {p}(1) + O _ {p}(1) = O _ {p}(1)$: Immediate from $o _ {p}(1) \subseteq O _ {p}(1)$ (`Result (6.7 comparison of stochastic orders)`) and $O _ {p}(1) + O _ {p}(1) = O _ {p}(1)$. (3) $o _ {p}(1)O _ {p}(1) = o _ {p}(1)$: Given $X _ {n} = o _ {p}(1)$, $Y _ {n} = O _ {p}(1)$, and ${\delta, \epsilon \gt 0}$, pick $M _ {\epsilon} \in (0, \infty)$ with $\limsup _ {n \to \infty} ℙ[\Vert Y _ {n}\Vert \gt M _ {\epsilon}] \le \epsilon$; from $\lbrace\Vert X _ {n}Y _ {n}\Vert \gt \delta\rbrace \subseteq \lbrace\Vert X _ {n}\Vert \gt \delta/M _ {\epsilon}\rbrace \cup \lbrace\Vert Y _ {n}\Vert \gt M _ {\epsilon}\rbrace$ we get $\limsup _ {n \to \infty} ℙ[\Vert X _ {n}Y _ {n}\Vert \gt \delta] \le 0 + \epsilon = \epsilon$ for all ${\epsilon \gt 0}$, hence $X _ {n}Y _ {n} = o _ {p}(1)$. (4) $o _ {p}(1) + o _ {p}(1) = o _ {p}(1)$ *and* $o _ {p}(1)o _ {p}(1) = o _ {p}(1)$: Follow from $\lbrace\Vert X _ {n} + Y _ {n}\Vert \gt \delta\rbrace \subseteq \lbrace\Vert X _ {n}\Vert \gt \delta/2\rbrace \cup \lbrace\Vert Y _ {n}\Vert \gt \delta/2\rbrace$ and $o _ {p}(1) \subseteq O _ {p}(1)$ in (3) (or from `Theorem 6.6` applied to $(X _ {n}, Y _ {n}) \xrightarrow{p} (0, 0){}$).

**Note.** The text points to continuous mapping. The probability form applies directly to the rules for two terms tending to zero. The individual rules are displayed together. Section 6.7 Stochastic Order Symbols. Source passage: Ch_06/Ch_06.md, lines 166-175; manuscript p. 160.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L515-L541). Also: [`result_6_7_stochastic_order_arithmetic_add`](../../../lean/Hansen_METRICS/Ch06/AsymptoticReview.lean#L543-L561)
