[Probability and Statistics: records](../README.md) / [`examples_ch18`](README.md)

### Example (18.4 envelope functions)

**Depends on:** Definition (18.3 empirical distribution function), Definition 18.2

**Statement.**
For example, take $g(x, \theta)=\mathbb{1}\lbrace x \leq \theta\rbrace$ for the EDF. This has envelope $G(x)=1$. As another example, take $g(x, \theta)=x^{\theta}$ with $x \in[0,1]$. This has envelope $G(x)=1$. As a final example, take $g(x, \theta)=x\left(y-x^{\prime} \theta\right)$ with $\Vert\theta\Vert \leq C$. This has envelope $G(x)=\Vert x y\Vert+\Vert x\Vert^{2} C$. This latter example shows that in some cases a finite envelope can only be achieved on a bounded parameter space.

**Note (addendum).** Mathematical completion: In the second example, $g(x, \theta) = x^{\theta}$ on $x \in [0, 1]$ admits the constant envelope $G(x) = 1$ only when the parameter space satisfies $\Theta \subset [0, \infty)$ (with the convention $0^{0} := 1$ when ${0 \in \Theta}$): if ${\theta \lt 0}$, then $x^{\theta} \to +\infty$ as $x \downarrow 0$ (and $0^{\theta}$ is undefined), so no finite envelope exists on $[0, 1]$. In the third example, writing the observation vector as $z = (x, y) \in ℝ^{k} \times ℝ$ and equipping $ℝ^{k}$ with the Euclidean norm $\Vert\cdot\Vert$, the triangle and Cauchy-Schwarz inequalities give $\Vert x(y - x^{\prime}\theta)\Vert \le \Vert x y\Vert + \Vert x\Vert\thinspace\vert x^{\prime}\theta\vert \le \Vert x y\Vert + \Vert x\Vert^{2}\Vert\theta\Vert \le \Vert x y\Vert + \Vert x\Vert^{2}C$ for all $\Vert\theta\Vert \le C$, yielding the Borel-measurable envelope $G(x, y) = \Vert x y\Vert + \Vert x\Vert^{2}C$ (requiring $𝔼\Vert X Y\Vert + C𝔼\Vert X\Vert^{2} \lt \infty$ for ULLN applications as in `hansen_2022_econometrics :: Theorem 22.2`).

**Note.** Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 110-110; manuscript p. 359.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
