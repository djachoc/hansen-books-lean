[Probability and Statistics: records](../README.md) / [`ch04`](README.md)

### Definition (4.18 componentwise vector events)

**Depends on:** Definition (4.18 column vector notation)

**Statement.**
Multivariate random vectors are written as

$$
    X=\left(\begin{array}{c}
    X _ {1} \cr
    X _ {2} \cr
    \vdots \cr
    X _ {m}
    \end{array}\right) .
$$

Some authors use the notation $\vec{X}$ or $𝐗$ to denote a random vector.

The equality $\lbrace X=x\rbrace$ and inequality $\lbrace X \leq x\rbrace$ hold if and only if they hold for all components. Thus $\lbrace X=x\rbrace$ means $\left\lbrace X _ {1}=x _ {1}, X _ {2}=x _ {2}, \ldots, X _ {m}=x _ {m}\right\rbrace$, and similarly $\lbrace X \leq x\rbrace$ means $\left\lbrace X _ {1} \leq x _ {1}, X _ {2} \leq x _ {2}, \ldots, X _ {m} \leq x _ {m}\right\rbrace$. The probability notation $ℙ[X \leq x]$ means $ℙ\left[X _ {1} \leq x _ {1}, X _ {2} \leq x _ {2}, \ldots, X _ {m} \leq x _ {m}\right]$.

**Note (addendum).** Mathematical completion: Note a key multivariate set-operation subtlety for $m \ge 2$: because componentwise $\le$ on $ℝ^{m}$ is a partial order rather than a total order, $\lbrace X \le x\rbrace = \bigcap _ {i=1}^{m}\lbrace X _ {i} \le x _ {i}\rbrace$ has complement $\lbrace X \le x\rbrace^{c} = \bigcup _ {i=1}^{m}\lbrace X _ {i} \gt x _ {i}\rbrace$, which strictly contains $\bigcap _ {i=1}^{m}\lbrace X _ {i} \gt x _ {i}\rbrace$ (hence $ℙ[\forall i,\thinspace X _ {i} \gt x _ {i}] \ne 1 - F(x)$ for $m \ge 2$).

**Note.** Section 4.18 Vector Notation. Source passage: Ch_04/Ch_04.md, lines 1069-1082; manuscript p. 100.
