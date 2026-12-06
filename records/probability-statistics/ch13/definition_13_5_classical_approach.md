[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition (13.5 classical approach)

**Depends on:** Definition 13.6, Definition 13.7

**Statement.**
Since both error probabilities cannot be simultaneously reduced some sort of trade-off needs to be adopted. The **classical approach** initiated by Neyman and Pearson is to **control** the size of the test – meaning bounding the size so that the probability of a Type I error is known – and then picking the test so as to maximize the power subject to this constraint. This remains today the dominate approach in economics.

**Note (addendum).** Mathematical completion: Formally, the classical Neyman and Pearson (1933) paradigm restricts attention to the convex set of $\text{level-}\alpha$ measurable tests $\Psi _ {\alpha} := \lbrace\psi : 𝒳^{n} \to [0, 1] \text{ Borel measurable} : \sup _ {F _ {0} \in ℱ _ {0}} 𝔼 _ {P _ {F _ {0}}^{\otimes n}}[\psi] \le \alpha\rbrace$ and seeks $\psi^{\ast} \in \Psi _ {\alpha}$ maximizing $\pi _ {\psi}(F _ {1}) = 𝔼 _ {P _ {F _ {1}}^{\otimes n}}[\psi]$ for $F _ {1} \in ℱ _ {1}$ (compare `hansen_2022_econometrics :: Definition (9.3 Type I error and size)`). When $ℱ _ {0} = \lbrace F _ {0}\rbrace$ and $ℱ _ {1} = \lbrace F _ {1}\rbrace$ are simple, `Theorem 13.5` (Neyman-Pearson Lemma) guarantees an explicit maximizer $\psi^{\ast} \in \Psi _ {\alpha}$; when $ℱ _ {1}$ is composite, a single test maximizing power simultaneously at all $F _ {1} \in ℱ _ {1}$ (a uniformly most powerful test) exists in one-sided monotone likelihood ratio families (`Example (13.12 uniformly most powerful normal test)`) but generally fails to exist for two-sided or multidimensional alternatives.

**Note.** Section 13.5 One-Sided Tests. Source passage: Ch_13/Ch_13.md, lines 164-164; manuscript p. 277.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Neyman, Jerzy and Egon S. Pearson (1933): “On the problem of the most efficient tests of statistical hypotheses,” *Philosophical Transactions of the Royal Society of London, Series A*, 231, 289-337. · [DOI 10.1098/rsta.1933.0009](https://doi.org/10.1098/rsta.1933.0009)
