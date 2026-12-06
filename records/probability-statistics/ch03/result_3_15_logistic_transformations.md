[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Result (3.15 logistic transformations)

**Depends on:** Definition (3.15 logistic distribution), Definition (3.9 exponential distribution), Definition (3.8 uniform distribution)

**Regime.** Independent unit-scale exponential variables in the first construction and one uniform variable on the unit interval in the second.

**Delivers.** Two representations of the logistic distribution.

**Statement.**
If $U _ {1}$ and $U _ {1}$ are independent exponential(1) then $X=\log U _ {1}-\log U _ {2}$ is Logistic. If $U \sim U[0,1]$ then $X=\log (U /(1-U)$ is Logistic.

**Proof.** Not proved in source.

**Note (printed slip).** The hypothesis is printed as “If $U _ 1$ and $U _ 1$ are independent exponential(1)”. Read $U _ 1$ and $U _ 2$, the two variables in $X=\log U _ 1-\log U _ 2$.

**Note (addendum).** Mathematical completion (omitted proof of logistic representations): (1) Let $U _ {1}, U _ {2}$ be independent $\mathop{\mathrm{exponential}}\nolimits(1)$ variables (`Definition (3.9 exponential distribution)`); since $ℙ[U _ {1} \gt 0, U _ {2} \gt 0] = 1$, $X = \log U _ {1} - \log U _ {2} = \log(U _ {1}/U _ {2})$ is finite almost surely. By Fubini's Theorem (Theorem A.23; Bass (2024, Theorem 11.3)) and $ℙ[U _ {1} \le y] = 1 - e^{-y}$ ($y \gt 0$), for every $x \in ℝ$ we have $ℙ[X \le x] = ℙ[U _ {1} \le e^{x}U _ {2}] = \int _ {0}^{\infty} (1 - e^{-e^{x}u _ {2}})e^{-u _ {2}}\thinspace du _ {2} = 1 - \int _ {0}^{\infty} e^{-(1+e^{x})u _ {2}}\thinspace du _ {2} = 1 - \frac{1}{1+e^{x}} = \frac{1}{1+e^{-x}}$. (2) If $U \sim U[0, 1]$ (`Definition (3.8 uniform distribution)`), then $U \in (0, 1)$ almost surely, so $X = \log(U/(1-U))$ (correcting the missing closing parenthesis in $\log(U/(1-U){}$) is well-defined almost surely; since the logit map $u \mapsto \log(u/(1-u))$ (`Example (12.9 log variance and logit)`) is strictly increasing from $(0, 1)$ onto $ℝ$ with inverse $u = (1 + e^{-x})^{-1} \in (0, 1)$, $ℙ[X \le x] = ℙ[U \le (1 + e^{-x})^{-1}] = \frac{1}{1+e^{-x}}$ for all $x \in ℝ$.

**Note.** Section 3.15 Logistic Distribution. Source passage: Ch_03/Ch_03.md, lines 365-365; manuscript p. 63.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found.

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch03/StudentTLogisticChiSq.lean#L1367-L1377)
