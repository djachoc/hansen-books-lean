[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

### Result (8.14 comparison of stochastic orders)

**Depends on:** Definition (8.14 little o in probability), Definition (8.14 boundedness in probability)

**Regime.** Random sequences with stochastic little-o or big-O bounds, and deterministic relative scales tending to zero in the rescaling assertion. No moment condition.

**Delivers.** Implications between stochastic little-o and big-O at the same and different scales.

**Statement.**
$O _ {p}(1)$ is weaker than $o _ {p}(1)$ in the sense that $Z _ {n}=o _ {p}(1)$ implies $Z _ {n}=O _ {p}(1)$ but not the reverse.
However, if $Z _ {n}=O _ {p}\left(a _ {n}\right)$ then $Z _ {n}=o _ {p}\left(b _ {n}\right)$ for any $b _ {n}$ such that $a _ {n} / b _ {n} \rightarrow 0$.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (rate guards and omitted proofs): Assume $Z _ n$ takes values in $ℝ^k$ ($k \ge 1$, with norm $\Vert\cdot\Vert$) and $a _ n, b _ n$ are deterministic sequences with $a _ n \ne 0$ and $b _ n \ne 0$ for all sufficiently large $n$ (cf. `hansen_2022_econometrics :: Result (6.7 comparison of stochastic orders)` and van der Vaart (1998, Lemma 2.12)). (1) $Z _ n = o _ p(1) \implies Z _ n = O _ p(1)$: If $\lim _ {n \to \infty}ℙ(\Vert Z _ n\Vert \gt \delta) = 0$ for every ${\delta \gt 0}$, then for any ${\epsilon \gt 0}$ setting $M _ \epsilon := 1$ gives $\limsup _ {n \to \infty}ℙ(\Vert Z _ n\Vert \gt 1) = 0 \le \epsilon$, so $Z _ n = O _ p(1)$. (2) *Failure of converse*: Deterministic $Z _ n \equiv 1$ satisfies $ℙ(\vert Z _ n\vert \gt 1) = 0$ ($Z _ n = O _ p(1){}$), whereas $ℙ(\vert Z _ n\vert \gt 1/2) = 1 \not\to 0$ ($Z _ n \ne o _ p(1){}$). (3) $Z _ n = O _ p(a _ n)$ *and* $a _ n / b _ n \to 0 \implies Z _ n = o _ p(b _ n)$: Fix ${\delta \gt 0}$ and ${\epsilon \gt 0}$. Since $a _ n^{-1}Z _ n = O _ p(1)$, there exists $M _ \epsilon \in (0, \infty)$ with $\limsup _ {n \to \infty}ℙ(\Vert a _ n^{-1}Z _ n\Vert \gt M _ \epsilon) \le \epsilon$. Since $\vert a _ n / b _ n\vert \to 0$, there exists $N$ such that $a _ n \ne 0$, $b _ n \ne 0$, and $M _ \epsilon \vert a _ n / b _ n\vert \le \delta$ for all $n \ge N$; for such $n$, $\lbrace\Vert b _ n^{-1}Z _ n\Vert \gt \delta\rbrace = \lbrace\Vert a _ n^{-1}Z _ n\Vert\thinspace\vert a _ n / b _ n\vert \gt \delta\rbrace \subseteq \lbrace\Vert a _ n^{-1}Z _ n\Vert \gt M _ \epsilon\rbrace$, so $\limsup _ {n \to \infty}ℙ(\Vert b _ n^{-1}Z _ n\Vert \gt \delta) \le \epsilon$. Letting ${\epsilon \downarrow 0}$ yields $\lim _ {n \to \infty}ℙ(\Vert b _ n^{-1}Z _ n\Vert \gt \delta) = 0$ for every ${\delta \gt 0}$, proving $Z _ n = o _ p(b _ n)$.

**Note.** Section 8.14 Stochastic Order Symbols. Source passage: Ch_08/Ch_08.md, lines 374-375; manuscript p. 174.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L99-L113). Also: [`result_8_14_comparison_stochastic_orders_part2_ne`](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L54-L72), [`result_8_14_comparison_stochastic_orders_part1`](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L32-L40), [`result_8_14_comparison_stochastic_orders_part2`](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L42-L52), [`result_8_14_comparison_stochastic_orders_converse_false`](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L74-L97)
