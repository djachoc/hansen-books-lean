[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.2 median regression model)

**Depends on:** Definition 24.1

**Statement.**
We can write the relationship between $Y$ and $X$ as the **median regression model**:

$$
    \begin{aligned}
    Y & =m(X)+e \cr
    \mathop{\mathrm{med}}\nolimits[e \mid X] & =0 .
    \end{aligned}
$$

As stated this is simply a definitional framework. $m(X)$ is the conditional median given the random variable $X$. The error $e$ is the deviation of $Y$ from its conditional median and by definition has a conditional median of zero.

**Note (addendum).** Mathematical completion: Well-posedness of $e = Y - m(X)$ as a random variable requires $x \mapsto m(x)$ to be Borel measurable (which holds automatically for $m(x) = \inf\lbrace y \in ℝ : F(y \mid x) \ge 0.5\rbrace$ from a regular conditional distribution). By translation equivariance $\lbrace Y - m(x) \le u\rbrace = \lbrace Y \le m(x) + u\rbrace$, the conditional CDF of $e$ given $X = x$ is $F _ {e \mid X}(u \mid x) = F(m(x) + u \mid x)$, so $\mathop{\mathrm{med}}\nolimits[e \mid X] = 0$ holds $P _ {X}$-almost surely in the generalized sense $F _ {e \mid X}(0- \mid X) \le 0.5 \le F _ {e \mid X}(0 \mid X)$ (with exact equality $ℙ[e \le 0 \mid X] = 0.5$ $P _ {X}$-a.s. when $F(\cdot \mid X)$ is continuous at $m(X){}$). Unlike conditional expectation (`Definition (2.6 conditional expectation from a density)`), this decomposition requires no integrability condition $𝔼\vert Y\vert \lt \infty$ (for instance, $e \mid X \sim \mathrm{Cauchy}(0, 1)$ is well-posed).

**Note.** Section 24.2 Median Regression. Source passage: Ch_24/Ch_24.md, lines 23-32; manuscript p. 789-790.
