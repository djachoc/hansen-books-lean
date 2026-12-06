[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Result (6.2 transformations of an i.i.d. sample)

**Depends on:** Definition 6.1

**Regime.** i.i.d. random vectors with a common transformation g, no moment condition.

**Delivers.** The transformed observations are i.i.d.

**Statement.**
A useful fact implied by probability theory is that transformations of i.i.d. variables are also i.i.d. That is, if $\left\lbrace X _ {i}: i=1, \ldots, n\right\rbrace$ are i.i.d. and if $Y _ {i}=g\left(X _ {i}\right)$ for a some function $g(x): ℝ^{m} \rightarrow ℝ^{q}$ then $\left\lbrace Y _ {i}: i=1, \ldots, n\right\rbrace$ are i.i.d.

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of `Result (6.2 transformations of an i.i.d. sample)`): Requires $n \ge 1$ and that $g : (ℝ^{m}, ℬ(ℝ^{m})) \to (ℝ^{q}, ℬ(ℝ^{q}))$ is Borel-measurable (without measurability, $Y _ {i} = g(X _ {i})$ need not be a random vector: if $(\Omega, 𝒜, ℙ) = ([0, 1], ℬ([0, 1]), \mathrm{Leb})$, $X _ {1}(\omega) = \omega$, and $g = \mathbb{1} _ {V}$ for a Vitali non-Borel set $V \subset [0, 1]$, then $\lbrace Y _ {1} = 1\rbrace = V \notin 𝒜$). *Proof* (`ProbabilityTheory.iIndepFun.comp` in `Mathlib`; cf. Bass (2024, Definition (independent sigma-fields)) and Bass (2024, Definition (i.i.d.)), `Result (2.4 transformation of a random variable)`, and companion `hansen_2022_econometrics :: Definition (4.2 random sample)`): Assuming $g$ is Borel-measurable, each composition $Y _ {i} = g \circ X _ {i}$ is $(𝒜, ℬ(ℝ^{q}))$-measurable since $Y _ {i}^{-1}(B) = X _ {i}^{-1}(g^{-1}(B)) \in 𝒜$ for every $B \in ℬ(ℝ^{q})$. For any Borel sets $B _ {1}, \dots, B _ {n} \in ℬ(ℝ^{q})$, the preimages $g^{-1}(B _ {i})$ belong to $ℬ(ℝ^{m})$, so mutual independence of $\lbrace X _ {1}, \dots, X _ {n}\rbrace$ gives $ℙ(\bigcap _ {i=1}^{n}\lbrace Y _ {i} \in B _ {i}\rbrace) = ℙ(\bigcap _ {i=1}^{n}\lbrace X _ {i} \in g^{-1}(B _ {i})\rbrace) = \prod _ {i=1}^{n}ℙ(X _ {i} \in g^{-1}(B _ {i})) = \prod _ {i=1}^{n}ℙ(Y _ {i} \in B _ {i})$, establishing mutual independence of $\lbrace Y _ {1}, \dots, Y _ {n}\rbrace$. Moreover, for every $B \in ℬ(ℝ^{q})$ and every $i \in \lbrace1, \dots, n\rbrace$, identical distribution $X _ {i} \sim \mu _ {F}$ yields $ℙ(Y _ {i} \in B) = ℙ(X _ {i} \in g^{-1}(B)) = \mu _ {F}(g^{-1}(B))$, so all $Y _ {i}$ share the common pushforward law $\mu _ {F} \circ g^{-1}$. Hence $\lbrace Y _ {1}, \dots, Y _ {n}\rbrace$ are i.i.d.

**Note.** Section 6.2 Samples. Source passage: Ch_06/Ch_06.md, lines 46-46; manuscript p. 130.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch06/SampleMomentsAndBLUE.lean#L65-L75)
