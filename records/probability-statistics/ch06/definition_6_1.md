[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Definition 6.1

**Depends on:** none

**Statement.**
**Definition 6.1** The collection of random vectors $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ are **independent and identically distributed (i.i.d.)** if they are mutually independent with identical marginal distributions $F$.

**Note (addendum).** The text explains mutual independence pair by pair: after the definition it says that each observation is independent from every other one. Taken literally that is pairwise independence, which is weaker than mutual independence once there are three or more observations. Mutual independence means that the joint distribution of all the observations is the product of their marginal distributions.

**Note (addendum).** Mathematical completion: Formally, for integers $n \ge 1$ and $m \ge 1$, Borel-measurable maps $X _ {1}, \dots, X _ {n} : (\Omega, 𝒜, ℙ) \to (ℝ^{m}, ℬ(ℝ^{m}))$ are independent and identically distributed (`ProbabilityTheory.iIndepFun` plus `ProbabilityTheory.IdentDistrib` in `Mathlib` / `StatLean`; Bass (2024, Definition (product measure)), Bass (2024, Definition (independent sigma-fields)), and Bass (2024, Definition (i.i.d.)); companion `hansen_2022_econometrics :: Definition (4.2 random sample)`) with common distribution function $F$ if and only if their joint pushforward law on $((ℝ^{m})^{n}, ℬ(ℝ^{m})^{\otimes n})$ equals the $n$-fold product measure $\mu _ {F}^{\otimes n}$ (where $\mu _ {F}$ is the Borel probability measure on $ℝ^{m}$ determined by $F$), equivalently $ℙ(\bigcap _ {i=1}^{n}\lbrace X _ {i} \in B _ {i}\rbrace) = \prod _ {i=1}^{n}\mu _ {F}(B _ {i})$ for all $B _ {1}, \dots, B _ {n} \in ℬ(ℝ^{m})$, or $ℙ(\bigcap _ {i=1}^{n}\lbrace X _ {i} \le x _ {i}\rbrace) = \prod _ {i=1}^{n}F(x _ {i})$ for all $x _ {1}, \dots, x _ {n} \in ℝ^{m}$ (Definition 4.11; Definition 4.22), or $𝔼[\exp(i\sum _ {j=1}^{n}u _ {j}^{\prime}X _ {j})] = \prod _ {j=1}^{n}\varphi _ {F}(u _ {j})$ for all $u _ {1}, \dots, u _ {n} \in ℝ^{m}$ (Bass (2024, Proposition 21.45)). When $n = 1$, mutual independence holds vacuously; when $n \ge 3$, mutual independence is strictly stronger than the pairwise independence ($i \ne j$) described in the next sentence (for independent Rademacher signs $W _ {1}, W _ {2} \in \lbrace\pm 1\rbrace$ and $W _ {3} = W _ {1}W _ {2}$, any two coordinates are independent yet $(W _ {1}, W _ {2}, W _ {3})$ is not mutually independent).

**Note.** Section 6.2 Samples. Source passage: Ch_06/Ch_06.md, lines 13-13; manuscript p. 128.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
