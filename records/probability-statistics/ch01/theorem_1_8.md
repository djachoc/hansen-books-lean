[Probability and Statistics: records](../README.md) / [`ch01`](README.md)

### Theorem 1.8

**Depends on:** Definition (1.11 permutation), Theorem 1.7, Definition (1.11 factorial notation)

**Regime.** Deterministic ordering of a group of N objects.

**Delivers.** Factorial count of all permutations.

**Statement.**
**Theorem 1.8** The number of **permutations** of a group of $N$ objects is $N!$

**Proof.**
Suppose you take a classroom of 30 students. How many ways can you arrange their order? Each arrangement is called a permutation. To calculate the number of permutations, observe that there are 30 students who can be placed first. Given this choice there are 29 students who can be placed second. Given these two choices there are 28 students for the third position, and so on. The total number of permutations is

$$
    30 \times 29 \times \cdots \times 1=30!
$$

Here, the symbol ! denotes the factorial. (See Section A.3.)

**Note (addendum).** Mathematical completion: Requires an integer $N \ge 0$ and a finite set $A$ of $N$ *distinct* (distinguishable) objects (`Fintype.card_perm` and `Nat.factorial` in `Mathlib`; $\vert A\vert = N$, whereas if objects fall into $r$ indistinguishable types with multiplicities $m _ {1} + \cdots + m _ {r} = N$ and some $m _ {j} \ge 2$, the number of distinct orderings is the multinomial count $\frac{N!}{m _ {1}!\cdots m _ {r}!} \lt N!$, cf. `Definition (3.5 multinomial counts)`). The printed argument checks only $N = 30$. For general $N \ge 1$, a permutation is a bijection $x : \lbrace1, \dots, N\rbrace \to A$: at each step $1 \le k \le N$, given distinct prior choices $(x _ {1}, \dots, x _ {k-1})$, position $k$ is chosen from $A \setminus \lbrace x _ {1}, \dots, x _ {k-1}\rbrace$ of constant cardinality $n _ {k} = N - (k - 1) = N - k + 1$, so Theorem 1.7 and Definition A.8 give $\prod _ {k=1}^{N} (N - k + 1) = N!$, while at $N = 0$ the unique empty bijection $\varnothing \to \varnothing$ matches ${0}! = 1$ (Definition A.8). For large $N$, parts 1 and 8 of Theorem A.28 give **Stirling's asymptotic formula** $N! = \Gamma(N + 1) = \sqrt{2\pi N}(N/e)^{N}(1 + O(1/N))$ as $N \to \infty$, refined for *every* integer $N \ge 1$ by Robbins's sharp two-sided bounds (Robbins (1955)): $\sqrt{2\pi N}(N/e)^{N}e^{1/(12N+1)} \lt N! \lt \sqrt{2\pi N}(N/e)^{N}e^{1/(12N)}$. *Proof of bounds*: Setting $d _ {n} := \log(n!/(n^{n+1/2}e^{-n}))$, we have $d _ {n} - d _ {n+1} = (n + \frac{1}{2})\log(1 + \frac{1}{n}) - 1 = \sum _ {k=1}^{\infty} \frac{t^{2k}}{2k+1}$ with $t := \frac{1}{2n+1} \in (0, \frac{1}{3}]$; since $(5/3)^{k-1}\cdot 3 \ge 2k + 1 \ge 3$ for all $k \ge 1$ (strict for $k \ge 3$), comparing with geometric series gives $\frac{1}{12n+1} - \frac{1}{12(n+1)+1} = \frac{1}{12n^{2}+14n+13/12} \lt \frac{1}{12n^{2}+12n+6/5} = \frac{t^{2}/3}{1 - 3t^{2}/5} \lt d _ {n} - d _ {n+1} \lt \frac{t^{2}/3}{1 - t^{2}} = \frac{1}{12n(n+1)} = \frac{1}{12n} - \frac{1}{12(n+1)}$, and telescoping over $n \ge N$ with $\lim _ {n \to \infty} d _ {n} = \frac{1}{2}\log(2\pi)$ (established in part 8 of Theorem A.28) yields $\frac{1}{12N+1} \lt d _ {N} - \frac{1}{2}\log(2\pi) \lt \frac{1}{12N}$.

**Note.** The book counts the successive positions in a class of 30 students and presents the theorem as the general solution. Section 1.11 Permutations and Combinations. Source passage: Ch_01/Ch_01.md, lines 423-423; proof lines 413-419; manuscript p. 12.

**Note (references).** (1) Robbins, Herbert (1955): “A remark on Stirling's formula,” *The American Mathematical Monthly*, 62, 26-29. · [DOI 10.2307/2308012](https://doi.org/10.2307/2308012)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch01.lean#L252-L256)
