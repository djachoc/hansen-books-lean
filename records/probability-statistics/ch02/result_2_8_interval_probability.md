[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Result (2.8 interval probability)

**Depends on:** Definition 2.7

**Regime.** A random variable with CDF F and a half-open interval (a, b]. No moment condition.

**Delivers.** Probability of the interval as a difference of CDF values.

**Statement.**
One way to think about the distribution function is in terms of differences. Take an interval $(a, b]$. The probability that $X \in(a, b]$ is $ℙ[a\lt X \leq b]=F(b)-F(a)$, the difference in the distribution function. Thus the difference between two points of the distribution function is the probability that $X$ lies in the interval.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of $ℙ[a \lt X \le b] = F(b) - F(a)$ and endpoint conventions): Requires $a \le b$ (for $a = b$, $(a, a] = \varnothing$ and $F(a) - F(a) = 0$; for $a \gt b$, $(a, b] = \varnothing$ has probability ${0}$ whereas $F(b) - F(a) \le 0$), and holds for *every* random variable $X$ (discrete, continuous, or mixed; see Bass (2024, Proposition 4.8) and `hansen_2022_econometrics :: Definition (2.2 probability distribution)`), not only continuous ones. Proof: For $a \le b$, $\lbrace X \le a\rbrace \subset \lbrace X \le b\rbrace$ and $\lbrace X \le b\rbrace = \lbrace X \le a\rbrace \sqcup \lbrace a \lt X \le b\rbrace$ is a disjoint union in $ℬ$. By Axiom 3 of Definition 1.2 (applied to $\lbrace X \le a\rbrace$, $\lbrace a \lt X \le b\rbrace$, and ${\varnothing, \varnothing, \ldots}$), $F(b) = ℙ[X \le b] = ℙ[X \le a] + ℙ[a \lt X \le b] = F(a) + ℙ[a \lt X \le b]$; subtracting the finite number $F(a) \in [0, 1]$ gives $ℙ[a \lt X \le b] = F(b) - F(a)$. More generally, using $F(x-) = ℙ[X \lt x]$ from Theorem 2.2, the other three interval endpoint conventions satisfy $ℙ[a \le X \le b] = F(b) - F(a-)$, $ℙ[a \lt X \lt b] = F(b-) - F(a)$, and $ℙ[a \le X \lt b] = F(b-) - F(a-)$.

**Note.** Section 2.8 Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 273-273; manuscript p. 30.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L207-L213). Also: [`result_2_8_interval_probability_real`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L215-L221)
