[Probability and Statistics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.10 continuous transformations)

**Depends on:** Theorem 7.7

**Statement.**
For example, if $Z _ {n} \xrightarrow[p]{ } c$ as $n \rightarrow \infty$ then

$$
    \begin{gathered}
    Z _ {n}+a \underset{p}{\longrightarrow} c+a \cr
    a Z _ {n} \underset{p}{\longrightarrow} a c \cr
    Z _ {n}^{2} \xrightarrow[p]{ } c^{2}
    \end{gathered}
$$

as the functions $h(u)=u+a, h(u)=a u$, and $h(u)=u^{2}$ are continuous. Also

$$
    \frac{a}{Z _ {n}} \underset{p}{\longrightarrow} \frac{a}{c}
$$

if $c \neq 0$. The condition $c \neq 0$ is important as the function $h(u)=a / u$ is not continuous at $u=0$.

**Note (addendum).** Mathematical completion: For the reciprocal $a / Z _ {n}$ with $c \ne 0$, finite-sample distributions may still satisfy $ℙ[Z _ {n} = 0] \gt 0$ (e.g., $Z _ {n} \sim \mathop{\mathrm{Bernoulli}}\nolimits(1 - 1/n) \xrightarrow{p} 1$); defining $h(u) = a / u$ for $u \ne 0$ and $h(0) = 0$ (matching division by zero in `Mathlib`) produces a Borel-measurable function on $ℝ$ that is continuous at $c \ne 0$ (since $\vert u - c\vert \le \vert c\vert / 2 \implies \vert u\vert \ge \vert c\vert / 2 \gt 0$, and $ℙ[Z _ {n} = 0] \le ℙ[\vert Z _ {n} - c\vert \ge \vert c\vert / 2] \to 0$). When $c = 0$ and $a \ne 0$, $a / Z _ {n}$ fails to converge in probability in general (e.g., $Z _ {n} = (-1)^{n} / n \xrightarrow{p} 0$ gives $a / Z _ {n} = (-1)^{n} n a$).

**Note.** Section 7.10 Continuous Mapping Theorem. Source passage: Ch_07/Ch_07.md, lines 290-306; manuscript p. 156-157.
