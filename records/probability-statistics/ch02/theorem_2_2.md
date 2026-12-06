[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Theorem 2.2

**Depends on:** Definition 2.7, Definition 1.2

**Regime.** F is a distribution function for any random variable. No moment condition.

**Delivers.** Monotonicity, tail limits and right-continuity of a distribution function.

**Statement.**
**Theorem 2.2 Properties of a CDF**. If $F(x)$ is a distribution function then

1. $F(x)$ is non-decreasing.
2. $\lim _ {x \rightarrow-\infty} F(x)=0$.
3. $\lim _ {x \rightarrow \infty} F(x)=1$.
4. $F(x)$ is right-continuous, meaning $\underset{x \downarrow x _ {0}}{\lim } F(x)=F\left(x _ {0}\right)$.

**Proof.**
Properties 1 and 2 are consequences of Axiom 1 (probabilities are non-negative). Property 3 is Axiom 2. Property 4 states that at points where $F(x)$ has a step, $F(x)$ is discontinuous to the left but continuous to the right. This property is due to the definition of the distribution function as $ℙ[X \leq x]$. If the definition were $ℙ[X\lt x]$ then $F(x)$ would be left-continuous.

**Note (addendum).** Mathematical completion (valid proof of parts 1–4, left-limit jump formula, and Lebesgue–Stieltjes converse): The printed remarks do not prove parts 1–4: part 1 uses monotonicity (which requires both Axioms 1 and 3), and parts 2–4 fail under Axioms 1–2 and finite additivity alone (e.g., a finitely additive diffuse charge on $ℕ$ gives $F(x) = 0$ for all $x \in ℝ$, violating $\lim _ {x\to\infty}F(x) = 1$) and critically require countable additivity (Axiom 3 in Definition 1.2; see Bass (2024, Proposition 21.1), Davidson (1994, Theorem 8.1), Davidson (1994, Theorem 8.2), and companion `hansen_2022_econometrics :: Definition (2.2 probability distribution)`). First establish continuity of probability from Axiom 3: if $B _ {1} \subset B _ {2} \subset \cdots$ in $ℬ$ with $B = \bigcup _ {n=1}^{\infty}B _ {n}$, setting $D _ {1} = B _ {1}$ and $D _ {n} = B _ {n} \setminus B _ {n-1}$ ($n \ge 2$) gives pairwise disjoint events with $\bigcup _ {k=1}^{n}D _ {k} = B _ {n}$ and $\bigcup _ {k=1}^{\infty}D _ {k} = B$, so $ℙ[B] = \sum _ {k=1}^{\infty}ℙ[D _ {k}] = \lim _ {n\to\infty}ℙ[B _ {n}]$; taking complements via part 1 of Theorem 1.2 for $A _ {1} \supset A _ {2} \supset \cdots$ with $A = \bigcap _ {n=1}^{\infty}A _ {n}$ gives $ℙ[A] = \lim _ {n\to\infty}ℙ[A _ {n}]$. Now (`ProbabilityTheory.cdf` in Mathlib): (1) If $x _ {1} \le x _ {2}$, $\lbrace X \le x _ {1}\rbrace \subset \lbrace X \le x _ {2}\rbrace$, so $F(x _ {1}) \le F(x _ {2})$ by part 4 of Theorem 1.2. (2) Since $X : S \to ℝ$ is real-valued ($\vert X(\omega)\vert \lt \infty$ for every $\omega \in S$), $A _ {n} := \lbrace X \le -n\rbrace \downarrow \varnothing$, so $\lim _ {n\to\infty}F(-n) = ℙ[\varnothing] = 0$ (part 2 of Theorem 1.2), and monotonicity of $F$ gives $\lim _ {x\to-\infty}F(x) = 0$. (3) Similarly, $B _ {n} := \lbrace X \le n\rbrace \uparrow S$, so $\lim _ {n\to\infty}F(n) = ℙ[S] = 1$ (Axiom 2), and monotonicity gives $\lim _ {x\to\infty}F(x) = 1$. (4) Fix $x _ {0} \in ℝ$; then $C _ {n} := \lbrace X \le x _ {0} + 1/n\rbrace \downarrow \bigcap _ {n=1}^{\infty}C _ {n} = \lbrace X \le x _ {0}\rbrace$, so $\lim _ {n\to\infty}F(x _ {0} + 1/n) = F(x _ {0})$, and monotonicity yields right-continuity $\lim _ {x\downarrow x _ {0}}F(x) = F(x _ {0})$. By contrast, approaching from below via $\lbrace X \le x _ {0} - 1/n\rbrace \uparrow \bigcup _ {n=1}^{\infty}\lbrace X \le x _ {0} - 1/n\rbrace = \lbrace X \lt x _ {0}\rbrace$ yields the left limit $F(x _ {0}-) := \lim _ {x\uparrow x _ {0}}F(x) = ℙ[X \lt x _ {0}]$ and jump identity $ℙ[X = x _ {0}] = ℙ[\lbrace X \le x _ {0}\rbrace \setminus \lbrace X \lt x _ {0}\rbrace] = F(x _ {0}) - F(x _ {0}-)$. Conversely (Lebesgue–Stieltjes correspondence), every function $F : ℝ \to ℝ$ satisfying parts 1–4 is the CDF of a unique Borel probability measure $\mu _ {F}$ on $(ℝ, ℬ(ℝ))$ with $\mu _ {F}((a, b]) = F(b) - F(a)$ (`StieltjesFunction.measure` in Mathlib; Bass (2024, Proposition 4.8), Bass (2024, Theorem 4.17), and Davidson (1994, Theorem 8.5)), realized explicitly on $((0, 1), ℬ((0, 1)), \lambda)$ (or on $[0, 1]$ after redefining $X$ at the two null endpoints) by the Skorokhod quantile random variable $X(u) := \inf\lbrace x \in ℝ : F(x) \ge u\rbrace$, which is finite for every $u \in (0, 1)$ (Bass (2024, Proposition 21.2)).

**Note.** The paragraph after the fourth property identifies the probability axioms used and discusses the direction of continuity. Section 2.7 Distribution Function. Source passage: Ch_02/Ch_02.md, lines 226-231; proof lines 237-237; manuscript p. 28-29.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (3) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L195-L203). Also: [`theorem_2_2_part1`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L171-L175), [`theorem_2_2_part4`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L189-L193)
