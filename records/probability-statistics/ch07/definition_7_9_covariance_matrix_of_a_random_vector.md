[Probability and Statistics: records](../README.md) / [`ch07`](README.md)

### Definition (7.9 covariance matrix of a random vector)

**Depends on:** none

**Statement.**
Our preceding discussion focused on the case where $X$ is real-valued (a scalar), but nothing important changes if we generalize to the case where $X \in ℝ^{m}$ is a vector.

The $m \times m$ covariance matrix of $X$ is

$$
    \Sigma=\mathop{\mathrm{var}}\nolimits[X]=𝔼\left[(X-\mu)(X-\mu)^{\prime}\right] .
$$

You can show that the elements of $\Sigma$ are finite if $𝔼\Vert X\Vert^{2}\lt\infty$.

**Note (addendum).** Mathematical completion: Here $\Vert x\Vert = (\sum _ {j=1}^{m} x _ {j}^{2})^{1/2}$ is the Euclidean norm on $ℝ^{m}$ ($m \ge 1$). To prove the stated finiteness claim, assume $𝔼\Vert X\Vert^{2} = \sum _ {j=1}^{m} 𝔼[X _ {j}^{2}] \lt \infty$: then for each $j \in \lbrace1, \dots, m\rbrace$, $𝔼[X _ {j}^{2}] \le 𝔼\Vert X\Vert^{2} \lt \infty$, so $𝔼\vert X _ {j}\vert \le (𝔼[X _ {j}^{2}])^{1/2} \lt \infty$ by `Theorem 2.9` (giving finite $\mu = 𝔼[X] \in ℝ^{m}$) and $\mathop{\mathrm{var}}\nolimits[X _ {j}] = 𝔼[(X _ {j} - \mu _ {j})^{2}] \le 𝔼[X _ {j}^{2}] \lt \infty$; for every $(j, k) \in \lbrace1, \dots, m\rbrace^{2}$, the elementary bound $\vert ab\vert \le \frac{1}{2}(a^{2} + b^{2})$ (or Cauchy–Schwarz `Theorem 4.11`) gives $𝔼\vert(X _ {j} - \mu _ {j})(X _ {k} - \mu _ {k})\vert \le \frac{1}{2}(\mathop{\mathrm{var}}\nolimits[X _ {j}] + \mathop{\mathrm{var}}\nolimits[X _ {k}]) \lt \infty$, so every entry $\Sigma _ {jk}$ is finite (and $\Sigma$ is symmetric positive semidefinite since $v^{\prime}\Sigma v = 𝔼[(v^{\prime}(X - \mu))^{2}] \ge 0$ for all $v \in ℝ^{m}$). Conversely, if $\mu \in ℝ^{m}$ and all diagonal entries $\Sigma _ {jj}$ are finite, then $𝔼\Vert X\Vert^{2} = \mathop{\mathrm{tr}}\nolimits(\Sigma) + \Vert\mu\Vert^{2} \lt \infty$.

**Note.** Here μ is the population mean vector. The text also gives a second-moment condition for finite entries. Section 7.9 Vector-Valued Moments. Source passage: Ch_07/Ch_07.md, lines 234-242; manuscript p. 155.
