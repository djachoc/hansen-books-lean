[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition 2.8

**Depends on:** Definition 2.7

**Statement.**
**Definition 2.8** If $X \sim F(x)$ and $F(x)$ is continuous then $X$ is a **continuous** random variable.

**Note (addendum).** Mathematical completion: By right-continuity of $F$ (part 4 of Theorem 2.2) and the jump identity $ℙ[X = x] = F(x) - F(x-)$ (Davidson (1994, Section 8.2)), continuity of $F$ on $ℝ$ is equivalent to $ℙ[X = x] = 0$ for every $x \in ℝ$ (an atomless or diffuse law, `MeasureTheory.NullSingletonClass` in Mathlib, formerly `NoAtoms`). Crucially, however, continuity of $F$ in Definition 2.8 is *strictly weaker* than *absolute continuity* of $F$ (equivalently $ℙ _ {X} \ll \lambda$ with respect to Lebesgue measure $\lambda$ in Bass (2024, Definition 13.1), which by the Radon–Nikodym theorem in Bass (2024, Theorem 13.4) and the Lebesgue second fundamental theorem of calculus in Bass (2024, Theorem 14.16) is the necessary and sufficient condition for $X$ to possess a probability density function $f \ge 0$ satisfying $F(x) = \int _ {-\infty}^{x}f(u)\thinspace du$). Counterexample (Cantor staircase; Bass (2024, Example 4.11) and Bass (2024, Proposition 14.7)): let $X = \sum _ {k=1}^{\infty}2B _ {k}3^{-k}$ with $B _ {k}$ i.i.d. $\mathrm{Bernoulli}(1/2)$; its CDF $F$ (the Cantor–Lebesgue singular function) is continuous and non-decreasing on $ℝ$ with $F(0) = 0$ and $F(1) = 1$, so $X$ is continuous under Definition 2.8, yet $X$ is supported on the middle-thirds Cantor set $C$ of Lebesgue measure $\lambda(C) = 0$ and $F'(x) = 0$ for all $x \in ℝ \setminus C$ (Lebesgue-a.e.), giving $\int _ {-\infty}^{\infty}F'(u)\thinspace du = 0 \lt 1 = F(1) - F(0)$, so $X$ is purely singular ($ℙ _ {X} \perp \lambda$ in Bass (2024, Theorem 13.5)) and admits no density function. Sections 2.10–2.14 implicitly restrict 'continuous random variable' to *absolutely continuous* random variables; compare `hansen_2022_econometrics :: Definition (2.2 probability distribution)` and `hansen_2022_econometrics :: Definition (2.2 probability density function)`.

**Note.** Section 2.8 Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 243-243; manuscript p. 29.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
