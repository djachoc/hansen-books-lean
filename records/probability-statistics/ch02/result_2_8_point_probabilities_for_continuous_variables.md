[Probability and Statistics: records](../README.md) / [`ch02`](README.md)

### Result (2.8 point probabilities for continuous variables)

**Depends on:** Definition 2.8, Result (2.8 interval probability)

**Regime.** Continuous CDF F. No moment condition.

**Delivers.** Zero probability at a specified point and equal strict and weak tail probabilities.

**Statement.**
One property of continuous random variables is that the probability that they equal any specific value is 0 .

An implication is that for continuous random variables we have the equalities

$$
    \begin{aligned}
    & ℙ[X\lt x]=ℙ[X \leq x]=F(x) \cr
    & ℙ[X \geq x]=ℙ[X\gt x]=1-F(x) .
    \end{aligned}
$$

**Proof.**
To see this take any number $x$. We can find the probability that $X$ equals $x$ by taking the limit of the sequence of probabilities that $X$ is in the interval $[x, x+\epsilon]$ as $\epsilon$ decreases to zero. This is

$$
    ℙ[X=x]=\lim _ {\epsilon \rightarrow 0} ℙ[x \leq X \leq x+\epsilon]=\lim _ {\epsilon \rightarrow 0} F(x+\epsilon)-F(x)=0
$$

when $F(x)$ is continuous.

**Note (addendum).** Mathematical completion (valid proof of $ℙ[X = x] = 0$ and tail equalities): The printed proof writes $ℙ[x \le X \le x + \epsilon] = F(x + \epsilon) - F(x)$, which is circular: by `Result (2.8 interval probability)`, $F(x + \epsilon) - F(x)$ equals $ℙ[x \lt X \le x + \epsilon]$ (strict on the left), so $ℙ[x \le X \le x + \epsilon] = ℙ[X = x] + F(x + \epsilon) - F(x)$ equals $F(x + \epsilon) - F(x)$ only if $ℙ[X = x] = 0$ is already assumed; moreover, $\lim _ {\epsilon \downarrow 0}(F(x + \epsilon) - F(x)) = 0$ holds for *every* CDF by right-continuity (part 4 of Theorem 2.2; Davidson (1994, Theorem 8.2)), even when $ℙ[X = x] \gt 0$ (e.g., for $X \equiv 0$ at $x = 0$). To prove $ℙ[X = x] = 0$ validly, one must shrink from the *left* using the left limit $F(x-)$ (Davidson (1994, Section 8.2)): for $n \ge 1$, the half-open intervals $A _ {n} := \lbrace x - 1/n \lt X \le x\rbrace$ satisfy $A _ {1} \supset A _ {2} \supset \cdots$ with $\bigcap _ {n=1}^{\infty}A _ {n} = \lbrace X = x\rbrace$ and $ℙ[A _ {n}] = F(x) - F(x - 1/n)$ by `Result (2.8 interval probability)`. Continuity of probability from above (Theorem 2.2) and continuity of $F$ at $x$ (as $X$ is continuous) yield $ℙ[X = x] = \lim _ {n\to\infty}ℙ[A _ {n}] = \lim _ {n\to\infty}(F(x) - F(x - 1/n)) = 0$. For the omitted second claim, $\lbrace X \le x\rbrace = \lbrace X \lt x\rbrace \sqcup \lbrace X = x\rbrace$ gives $F(x) = ℙ[X \le x] = ℙ[X \lt x] + ℙ[X = x] = ℙ[X \lt x]$, and taking complements (part 1 of Theorem 1.2) gives $ℙ[X \ge x] = 1 - ℙ[X \lt x] = 1 - F(x) = 1 - ℙ[X \le x] = ℙ[X \gt x]$.

**Note.** The following sentences take the limit of the probabilities of shrinking intervals through the continuity condition on folio 31. Section 2.8 Continuous Random Variables. Source passage: Ch_02/Ch_02.md, lines 276-276, 286-293; proof lines 277-283; manuscript p. 30-31.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L223-L234). Also: [`result_2_8_point_probabilities_continuous_tails`](../../../lean/Hansen_PSE/Ch02/LawsAndDensities.lean#L236-L261)
