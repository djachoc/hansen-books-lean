[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Definition (2.22 censored random variable)

**Depends on:** Definition 2.1

**Statement.**
Sometimes a boundary constraint is forced on a random variable. For example, let $X$ be a desired level of consumption, but $X^{\ast}$ is constrained to satisfy $X^{\ast} \leq c$ (censored from above). In this case if $X\gt c$, the constrained consumption will satisfy $X^{\ast}=c$. We can write this as

$$
    X^{\ast}=\left\lbrace\begin{array}{cc}
    X, & X \leq c \cr
    c, & X\gt c .
    \end{array}\right.
$$

Similarly if $X^{\ast}$ is constrained to satisfy $X^{\ast} \geq c$ then when $X\lt c$ the constrained version will satisfy $X^{\ast}=c$. We can write this as

$$
    X^{\ast}=\left\lbrace\begin{array}{cc}
    X, & X \geq c \cr
    c, & X\lt c .
    \end{array}\right.
$$

Censoring is related to truncation but is different. Under truncation the random variables exceeding the boundary are excluded. Under censoring they are transformed to satisfy the constraint.

**Note (addendum).** Mathematical completion: Equivalently in lattice notation, upper censoring at $c \in ℝ$ is $X^{\ast} = \min(X, c) = X \wedge c$ and lower censoring at $c \in ℝ$ is $X^{\ast} = \max(X, c) = X \vee c$ (yielding the Tobit transformation $Y = \max(Y^{\ast}, 0)$ at $c = 0$ in companion `hansen_2022_econometrics :: Definition (27.2 Tobit regression model)`). Because $x \mapsto \min(x, c)$ and $x \mapsto \max(x, c)$ are continuous (${1}$-Lipschitz), hence Borel measurable on $ℝ$ (Bass (2024, Proposition 5.6) and Bass (2024, Proposition 5.7)), $X^{\ast}$ is always a well-defined random variable on $(S, ℬ, ℙ)$.

**Note.** Section 2.22 Censored Distributions. Source passage: Ch_02/Ch_02.md, lines 1102-1120; manuscript p. 47-48.

**Note (references).** (1) Bass, Richard F. (2024): *Real Analysis for Graduate Students*, Version 5.0, self-published. · No DOI, ISBN or JSTOR identifier found. (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
