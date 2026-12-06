[Econometrics: records](../README.md) / [`ch04`](README.md)

### Definition (4.2 random sample)

**Depends on:** Assumption 3.1

**Statement.**
The simplest context is when the observations are mutually independent in which case we say that they are **independent and identically distributed** or **i.i.d.** It is also common to describe i.i.d. observations as a **random sample**.

**Note (addendum).** Mathematical completion: In `Mathlib` / `StatLean` (`ProbabilityTheory.iIndepFun`), mutual independence of $n \ge 1$ observation pairs $(Y _ {1}, X _ {1}), \dots, (Y _ {n}, X _ {n})$ taking values in $ℝ \times ℝ^{k}$ means their joint pushforward law on $(ℝ \times ℝ^{k})^{n}$ equals the $n$-fold product measure $P _ {Y,X}^{\otimes n}$ (`hansen_2022_probabilitystatistics :: Definition 6.1`, `hansen_2022_probabilitystatistics :: Definition 6.2`), where $P _ {Y,X}$ is the common marginal distribution from `Assumption 3.1`. Mutual independence is strictly stronger than the pairwise independence ($i \ne j$) discussed after `Assumption 4.1` whenever $n \ge 3$: for independent Rademacher signs $W _ {1}, W _ {2} \in \lbrace\pm 1\rbrace$ and $W _ {3} = W _ {1}W _ {2}$, any two coordinates are independent yet $(W _ {1}, W _ {2}, W _ {3})$ is not mutually independent.

**Note.** Section 4.2 uses the identical marginal distributions specified in Assumption 3.1. Section 4.2 Random Sampling. Source passage: Ch_04/Ch_04.md, lines 13-13; manuscript p. 98.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
