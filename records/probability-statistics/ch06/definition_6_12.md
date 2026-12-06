[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Definition 6.12

**Depends on:** Definition (6.2 observation and sample)

**Statement.**
**Definition 6.12** The **order statistics** of $\left\lbrace X _ {1}, \ldots, X _ {n}\right\rbrace$ are the ordered values sorted in ascending order. They are denoted by $\left\lbrace X _ {(1)}, \ldots, X _ {(n)}\right\rbrace$.

**Note (addendum).** Mathematical completion: Order statistics require $n \ge 1$ and real-valued scalar observations $X _ {1}, \dots, X _ {n} \in ℝ$ (David and Nagaraja (2003, Section 2.1)). Allowing ties, ascending order means non-decreasing inequalities $X _ {(1)} \le X _ {(2)} \le \dots \le X _ {(n)}$ preserving multiplicities. Each $X _ {(j)}$ ($1 \le j \le n$) is a Borel-measurable random variable via the explicit min-max formula $X _ {(j)} = \min _ {S \subseteq \lbrace1,\dots,n\rbrace,\thinspace \vert S\vert = j}\max _ {i \in S}X _ {i}$, equivalently via the empirical-distribution switching identity $\lbrace X _ {(j)} \le x\rbrace = \lbrace\sum _ {i=1}^{n}\mathbb{1}\lbrace X _ {i} \le x\rbrace \ge j\rbrace = \lbrace\widehat{F} _ {n}(x) \ge j/n\rbrace$ for all $x \in ℝ$ (cf. van der Vaart (1998, Lemma 21.1) and `Definition (11.12 empirical distribution function)`).

**Note.** Section 6.16 Order $\text{Statistics}{}^{\ast}$. Source passage: Ch_06/Ch_06.md, lines 603-603; manuscript p. 142.

**Note (references).** (1) David, Herbert A. and Haikady N. Nagaraja (2003): *Order Statistics*, Third Edition, Wiley. · [DOI 10.1002/0471722162](https://doi.org/10.1002/0471722162) · [ISBN 0-471-38926-9](https://openlibrary.org/isbn/0471389269) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
