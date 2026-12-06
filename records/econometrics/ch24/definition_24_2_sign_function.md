[Econometrics: records](../README.md) / [`ch24`](README.md)

### Definition (24.2 sign function)

**Depends on:** none

**Statement.**
Define the sign function

$$
    \frac{d}{d x}\vert x\vert=\mathop{\mathrm{sgn}}\nolimits(x)=\left\lbrace\begin{array}{cc}
    \mathbb{1}\lbrace x\gt0\rbrace-\mathbb{1}\lbrace x\lt0\rbrace, & x \neq 0 \cr
    0 & x=0 .
    \end{array}\right.
$$

**Note (addendum).** Mathematical completion: Because $x \mapsto \vert x\vert$ has left derivative $-1$ and right derivative $+1$ at $x = 0$, it is not classically differentiable at ${0}$ (writing $\frac{d}{dx}\vert x\vert = \mathop{\mathrm{sgn}}\nolimits(x)$ at $x = 0$ is a convention rather than a two-sided limit). In convex analysis, the convex subdifferential of $\vert\cdot\vert$ is $\partial\vert x\vert = \lbrace\mathop{\mathrm{sgn}}\nolimits(x)\rbrace$ for $x \ne 0$ and the closed interval $\partial\vert0\vert = [-1, 1]$ at $x = 0$; setting $\mathop{\mathrm{sgn}}\nolimits(0) = 0$ selects the symmetric midpoint of ${\partial\vert0\vert}$ and defines a bounded Borel-measurable weak derivative ($\vert\mathop{\mathrm{sgn}}\nolimits(x)\vert \le 1$, $\vert b\vert - \vert a\vert = \int _ {a}^{b}\mathop{\mathrm{sgn}}\nolimits(u)\thinspace du$ for all $a, b \in ℝ$).

**Note.** Section 24.2 Median Regression. Source passage: Ch_24/Ch_24.md, lines 47-54; manuscript p. 790.
