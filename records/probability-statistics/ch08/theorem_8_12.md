[Probability and Statistics: records](../README.md) / [`ch08`](README.md)

### Theorem 8.12

**Depends on:** Definition (8.14 deterministic order symbols), Definition (8.14 little o in probability), Definition (8.14 boundedness in probability), Theorem 7.3

**Regime.** A random variable sequence, exponent δ > 0 and deterministic scale aₙ bounding its absolute δ-moment in big-O or little-o order.

**Delivers.** Stochastic big-O or little-o at scale aₙ raised to the reciprocal exponent.

**Statement.**
**Theorem 8.12** If $Z _ {n}$ is a random variable which satisfies

$$
    𝔼\left\vert Z _ {n}\right\vert^{\delta}=O\left(a _ {n}\right)
$$

for some sequence $a _ {n}$ and ${\delta\gt0}$ then

$$
    Z _ {n}=O _ {p}\left(a _ {n}^{1 / \delta}\right) .
$$

Similarly, $𝔼\left\vert Z _ {n}\right\vert^{\delta}=o\left(a _ {n}\right)$ implies $Z _ {n}=o _ {p}\left(a _ {n}^{1 / \delta}\right)$.

**Proof.**
The assumptions imply that there is some $M\lt\infty$ such that $𝔼\left\vert Z _ {n}\right\vert^{\delta} \leq M a _ {n}$ for all $n$. For any ${\epsilon\gt0}$ set $B=\left(\frac{M}{\epsilon}\right)^{1 / \delta}$. Then using Markov's inequality (7.3)

$$
    ℙ\left[a _ {n}^{-1 / \delta}\left\vert Z _ {n}\right\vert\gt B\right]=ℙ\left[\left\vert Z _ {n}\right\vert^{\delta}\gt\frac{M a _ {n}}{\epsilon}\right] \leq \frac{\epsilon}{M a _ {n}} 𝔼\left\vert Z _ {n}\right\vert^{\delta} \leq \epsilon
$$

as required.

**Note (printed slip).** The proof cites "Markov's inequality (7.3)". The number is that of Theorem 7.3 (Markov's Inequality), not of equation (7.3), which in Chapter 7 is a bound on the variance of the sample mean.

**Note (addendum).** Mathematical completion: Assume $a _ n \gt 0$ for all $n \ge 1$ (or for all $n \ge N _ 0$) so that $a _ n^{1/\delta} \gt 0$ and $a _ n^{-1/\delta} \gt 0$ are well-defined positive real powers for arbitrary ${\delta \gt 0}$ (cf. `hansen_2022_econometrics :: Theorem 6.11`, van der Vaart (1998, Example 2.6), and Bass (2024, Proposition 21.36)). In the printed proof of the $O(a _ n)$ claim, take $M \in (0, \infty)$ strictly positive (e.g., replacing $M$ by $\max(M, 1) \gt 0$ when $𝔼\vert Z _ n\vert^\delta = 0$) so that $B = (M/\epsilon)^{1/\delta} \gt 0$ and the threshold $Ma _ n / \epsilon \gt 0$ in Markov's inequality (`Theorem 7.3`) does not divide by zero. For the omitted proof of the $\text{little-}o$ claim: suppose $a _ n \gt 0$ and $𝔼\vert Z _ n\vert^\delta = o(a _ n)$, i.e., $a _ n^{-1}𝔼\vert Z _ n\vert^\delta \to 0$ as $n \to \infty$. Fix any ${\eta \gt 0}$; since ${\delta \gt 0}$ and $a _ n \gt 0$, strict monotonicity of $u \mapsto u^\delta$ on $[0, \infty)$ gives $\lbrace a _ n^{-1/\delta}\vert Z _ n\vert \gt \eta\rbrace = \lbrace\vert Z _ n\vert^\delta \gt \eta^\delta a _ n\rbrace$ with $\eta^\delta a _ n \gt 0$, so `Theorem 7.3` yields $ℙ(a _ n^{-1/\delta}\vert Z _ n\vert \gt \eta) \le \eta^{-\delta}a _ n^{-1}𝔼\vert Z _ n\vert^\delta \to 0$ as $n \to \infty$, proving $a _ n^{-1/\delta}Z _ n = o _ p(1)$ and $Z _ n = o _ p(a _ n^{1/\delta})$. Both assertions extend verbatim to random vectors $Z _ n \in ℝ^k$ on replacing $\vert Z _ n\vert$ with $\Vert Z _ n\Vert$, whereas the converses fail without uniform integrability (for $ℙ(Z _ n = n) = 1/n$ and $ℙ(Z _ n = 0) = 1 - 1/n$, $Z _ n = o _ p(1)$ yet $𝔼\vert Z _ n\vert^\delta = n^{\delta - 1} \not\to 0$ for all ${\delta \ge 1}$).

**Note.** The displayed proof treats the big-O assertion. The little-o assertion follows the word “Similarly” in the statement. Section 8.14 Stochastic Order Symbols. Source passage: Ch_08/Ch_08.md, lines 392-404; proof lines 406-412; manuscript p. 174.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (3) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L194-L210). Also: [`theorem_8_12_part1`](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L167-L178), [`theorem_8_12_part2`](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L180-L192), [`theorem_8_12_bochner`](../../../lean/Hansen_PSE/Ch08/StochasticOrders.lean#L212-L247)
