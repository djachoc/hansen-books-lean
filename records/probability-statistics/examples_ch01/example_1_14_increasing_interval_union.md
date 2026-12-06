[Probability and Statistics: records](../README.md) / [`examples_ch01`](README.md)

### Example (1.14 increasing interval union)

**Depends on:** Definition 1.6

**Statement.**
The infinite union in part 3 includes all elements which are an element of $A _ {i}$ for some $i$. An example is $\bigcup _ {i=1}^{\infty}[0,1-1 / i]=[0,1)$.

**Note (addendum).** Mathematical completion: At $i = 1$, $[0, 1 - 1/1] = [0, 0] = \lbrace0\rbrace$. To prove $\bigcup _ {i=1}^{\infty} [0, 1 - 1/i] = [0, 1)$, note first that $1 - 1/i \lt 1$ for every $i \ge 1$ gives $[0, 1 - 1/i] \subseteq [0, 1)$ and hence $\bigcup _ {i=1}^{\infty} [0, 1 - 1/i] \subseteq [0, 1)$; conversely, for any $x \in [0, 1)$, $1 - x \gt 0$, so by the Archimedean property of $ℝ$ there exists an integer $i \gt 1/(1 - x)$ (automatically $i \ge 2$ since $x \ge 0$), yielding $0 \le x \lt 1 - 1/i$ and thus $x \in [0, 1 - 1/i]$. Under the uniform Lebesgue probability measure on $[0, 1]$ (Davidson (1994, Example 7.3)), the nested intervals $A _ {i} = [0, 1 - 1/i]$ increase to $[0, 1)$ and illustrate continuity of probability from below (Bass (2024, Proposition 3.5)): $ℙ[[0, 1)] = \lim _ {i \to \infty}(1 - 1/i) = 1 = ℙ[[0, 1]]$.

**Note.** Section 1.14 Sigma Fields. Source passage: Ch_01/Ch_01.md, lines 597-597; manuscript p. 16.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
