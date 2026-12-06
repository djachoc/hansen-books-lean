[Econometrics: records](../README.md) / [`ch01`](README.md)

### Definition (1.5 independently distributed observations)

**Depends on:** Definition (1.3 observation indices)

**Statement.**
By mutual independence we mean that the $i^{t h}$ observation $\left(Y _ {i}, X _ {i}\right)$ is independent of the $j^{t h}$ observation $\left(Y _ {j}, X _ {j}\right)$ for $i \neq j$. In this case we say that the data are **independently distributed**. (Sometimes the label “independent” is misconstrued. It is a statement about the relationship between observations $i$ and $j$, not a statement about the relationship between $Y _ {i}$ and $X _ {i}$.)

**Note (addendum).** The text explains mutual independence pair by pair: observation i is independent of observation j whenever i and j differ. Taken literally that is pairwise independence, which is weaker than mutual independence once there are three or more observations. Mutual independence means that the joint distribution of all the observations is the product of their marginal distributions.

**Note (addendum).** Mathematical completion: Complementing the preceding note in measure-theoretic form (`ProbabilityTheory.iIndepFun` in `Mathlib`; `hansen_2022_probabilitystatistics :: Definition 6.1`), measurable observation vectors $W _ {i} = (Y _ {i}, X _ {i}) : (\Omega, ℱ, ℙ) \to (ℝ^{1+k}, ℬ(ℝ^{1+k}))$ ($i = 1, \dots, n$) are mutually independent if and only if $ℙ(\bigcap _ {i=1}^{n}\lbrace W _ {i} \in B _ {i}\rbrace) = \prod _ {i=1}^{n}ℙ(W _ {i} \in B _ {i})$ for all Borel sets $B _ {1}, \dots, B _ {n} \in ℬ(ℝ^{1+k})$ (equivalently, the joint pushforward law on $(ℝ^{1+k})^{n}$ equals the product measure $\bigotimes _ {i=1}^{n} P _ {W _ {i}}$). Pairwise independence ($W _ {i} \perp W _ {j}$ for all $i \ne j$) fails to imply mutual independence for every $n \ge 3$: if $U _ {1}, U _ {2}$ are independent $\mathrm{Rademacher}(\pm 1)$ variables ($ℙ[U _ {1} = \pm 1] = ℙ[U _ {2} = \pm 1] = 1/2$) and $U _ {3} := U _ {1}U _ {2}$ (with $U _ {i} \equiv 0$ for $i \gt 3$), then $ℙ[U _ {i} = a, U _ {j} = b] = 1/4 = ℙ[U _ {i} = a]ℙ[U _ {j} = b]$ for all $1 \le i \lt j \le 3$ and $a, b \in \lbrace-1, 1\rbrace$, yet $ℙ[U _ {1} = 1, U _ {2} = 1, U _ {3} = -1] = 0 \ne 1/8 = \prod _ {i=1}^{3}ℙ[U _ {i} = a _ {i}]$. Meanwhile, within each observation $i$, the joint marginal law $P _ {W _ {i}}$ of $(Y _ {i}, X _ {i})$ on $ℝ^{1+k}$ is unrestricted and need not factorize as $P _ {Y _ {i}} \otimes P _ {X _ {i}}$.

**Note.** Section 1.5 Standard Data Structures. Source passage: Ch_01/Ch_01.md, lines 100-100; manuscript p. 5.

**Note (references).** (1) Hansen, Bruce E. (2022): *Probability and Statistics for Economists*, Princeton University Press. · [ISBN 978-0-691-23594-3](https://press.princeton.edu/books/hardcover/9780691235943/probability-and-statistics-for-economists)
