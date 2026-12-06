[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Result (A.3 factorial recurrence)

**Depends on:** Definition A.8

**Regime.** deterministic; positive integer n

**Delivers.** factorial recurrence identity

**Statement.**
A simple recurrance property is $n!=n \times(n-1)!$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of factorial recurrence): Holds for every positive integer $n \in ℤ _ {\ge 1}$ (`Nat.factorial_succ` in `Mathlib`: $(m + 1)! = (m + 1) \cdot m!$ for $m \in ℕ$; at $n = 0$, $(n - 1)! = (-1)!$ is undefined). *Proof*: By `Definition A.8`, for $n = 1$ we have $1! = \prod _ {i=1}^{1} i = 1 = 1 \times 1 = 1 \times 0!$; for any integer $n \ge 2$, splitting off the $i = n$ factor of the finite product gives $n! = \prod _ {i=1}^{n} i = n \times \prod _ {i=1}^{n-1} i = n \times (n - 1)!$.

**Note.** Section A.3 Factorial. Source passage: Appendix_A/Appendix_A.md, lines 61-61; manuscript p. 373.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L334-L338)
