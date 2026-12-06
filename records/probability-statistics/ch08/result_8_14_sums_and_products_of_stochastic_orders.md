[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

### Result (8.14 sums and products of stochastic orders)

**Depends on:** Definition (8.14 little o in probability), Definition (8.14 boundedness in probability), Theorem 8.6, Theorem 8.7

**Regime.** Random sequences of the indicated stochastic orders, no moment condition.

**Delivers.** Stochastic orders for sums and products of vanishing and bounded sequences.

**Statement.**
For example,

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

**Proof.**
There are many simple rules for manipulating $o _ {p}(1)$ and $O _ {p}(1)$ sequences which can be deduced from the continuous mapping theorem or Slutsky's Theorem.

**Note (addendum).** Mathematical completion (union-bound proofs and Prohorov subsequential justification of all six rules): Assume for each $n \ge 1$ that the paired sequences $X _ n, Y _ n$ are defined on a common probability space $(\Omega _ n, ℱ _ n, ℙ _ n)$ with conformable dimensions and submultiplicative norms ($\Vert X _ n + Y _ n\Vert \le \Vert X _ n\Vert + \Vert Y _ n\Vert$, $\Vert X _ n Y _ n\Vert \le \Vert X _ n\Vert\thinspace\Vert Y _ n\Vert$; cf. `hansen_2022_econometrics :: Result (6.7 stochastic order arithmetic)`). Contrary to the preceding prose sentence, the four identities involving $O _ p(1)$ cannot be deduced by applying `Theorem 8.6` or `Theorem 8.7` directly to the full sequence because an $O _ p(1)$ sequence need not converge in distribution (e.g., $Y _ n = (-1)^n$). Instead, they hold both by elementary union bounds and via Prohorov's subsequential compactness theorem: (1) *Direct union-bound proofs*: Given $X _ n = O _ p(1)$, $Y _ n = O _ p(1)$, and ${\epsilon \gt 0}$, pick $M _ 1, M _ 2 \in (0, \infty)$ with $\limsup _ {n \to \infty}ℙ(\Vert X _ n\Vert \gt M _ 1) \le \epsilon/2$ and $\limsup _ {n \to \infty}ℙ(\Vert Y _ n\Vert \gt M _ 2) \le \epsilon/2$; since $\lbrace\Vert X _ n + Y _ n\Vert \gt M _ 1 + M _ 2\rbrace$ and $\lbrace\Vert X _ n Y _ n\Vert \gt M _ 1 M _ 2\rbrace$ lie inside $\lbrace\Vert X _ n\Vert \gt M _ 1\rbrace \cup \lbrace\Vert Y _ n\Vert \gt M _ 2\rbrace$, subadditivity gives $\limsup _ {n \to \infty}ℙ(\Vert X _ n + Y _ n\Vert \gt M _ 1 + M _ 2) \le \epsilon$ and $\limsup _ {n \to \infty}ℙ(\Vert X _ n Y _ n\Vert \gt M _ 1 M _ 2) \le \epsilon$, proving $O _ p(1) + O _ p(1) = O _ p(1)$ and $O _ p(1)O _ p(1) = O _ p(1)$ (and hence $o _ p(1) + O _ p(1) = O _ p(1)$ via $o _ p(1) \subseteq O _ p(1)$ from `Result (8.14 comparison of stochastic orders)`). If $X _ n = o _ p(1)$ and $Y _ n = O _ p(1)$, for any ${\delta, \epsilon \gt 0}$ pick $M _ \epsilon \gt 0$ with $\limsup _ {n \to \infty}ℙ(\Vert Y _ n\Vert \gt M _ \epsilon) \le \epsilon$; then $\lbrace\Vert X _ n Y _ n\Vert \gt \delta\rbrace \subseteq \lbrace\Vert X _ n\Vert \gt \delta/M _ \epsilon\rbrace \cup \lbrace\Vert Y _ n\Vert \gt M _ \epsilon\rbrace$ gives $\limsup _ {n \to \infty}ℙ(\Vert X _ n Y _ n\Vert \gt \delta) \le 0 + \epsilon = \epsilon$ for all ${\epsilon \gt 0}$, proving $o _ p(1)O _ p(1) = o _ p(1)$ (and $o _ p(1)o _ p(1) = o _ p(1)$, while $o _ p(1) + o _ p(1) = o _ p(1)$ follows from $\lbrace\Vert X _ n + Y _ n\Vert \gt \delta\rbrace \subseteq \lbrace\Vert X _ n\Vert \gt \delta/2\rbrace \cup \lbrace\Vert Y _ n\Vert \gt \delta/2\rbrace$ or `Theorem 8.7` at $Z = c = 0$). (2) *Prohorov + CMT/Slutsky route*: By van der Vaart (1998, Theorem 2.4), Billingsley (1999, Theorem 5.1), and Billingsley (1999, Theorem 5.2), $X _ n = O _ p(1)$ and $Y _ n = O _ p(1)$ imply $(X _ n, Y _ n)$ is uniformly tight, so every subsequence $(n _ m)$ admits a further subsequence $(n _ {m _ j})$ with $(X _ {n _ {m _ j}}, Y _ {n _ {m _ j}}) \xrightarrow{d} (X, Y)$; applying `Theorem 8.6` gives $X _ {n _ {m _ j}} + Y _ {n _ {m _ j}} \xrightarrow{d} X + Y$ and $X _ {n _ {m _ j}}Y _ {n _ {m _ j}} \xrightarrow{d} XY$ (and if $X _ n = o _ p(1)$, `Theorem 8.7` gives $X _ {n _ {m _ j}}Y _ {n _ {m _ j}} \xrightarrow{p} 0$, whence $X _ n Y _ n \xrightarrow{p} 0$), so Prohorov's converse yields $X _ n + Y _ n = O _ p(1)$ and $X _ n Y _ n = O _ p(1)$ (with general rate rules $O _ p(a _ n)O _ p(b _ n) = O _ p(a _ n b _ n)$ and $o _ p(a _ n)O _ p(b _ n) = o _ p(a _ n b _ n)$ for $a _ n, b _ n \ne 0$).

**Note.** The sentence preceding the six identities attributes them to continuous mapping or Slutsky’s theorem and gives no further derivation. Section 8.14 Stochastic Order Symbols. Source passage: Ch_08/Ch_08.md, lines 415-426; proof lines 414-414; manuscript p. 174.

**Note (references).** (1) Billingsley, Patrick (1999): *Convergence of Probability Measures*, Second Edition, New York: Wiley. · [DOI 10.1002/9780470316962](https://doi.org/10.1002/9780470316962) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L309-L341). Also: [`result_8_14_sums_products_stochastic_orders_part1`](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L249-L257), [`result_8_14_sums_products_stochastic_orders_part6`](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L299-L307)
