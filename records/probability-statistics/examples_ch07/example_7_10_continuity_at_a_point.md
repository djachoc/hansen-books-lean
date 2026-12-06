[Probability and Statistics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.10 continuity at a point)

**Depends on:** Definition 7.4

**Statement.**
In words, a function is continuous if small changes in an input result in small changes in the output. A function is discontinuous if small changes in an input result in large changes in the output. This is illustrated by Figure 7.2. Each panel displays a function; the one in panel (a) is continuous, the one in panel (b) is discontinuous.

Examine panel (a), which displays a continuous function $h(x)$. On the x-axis, the point $c$ is marked, and the set $\lbrace\vert x-c\vert \leq \delta\rbrace$ is marked by the parenthesis. On the y-axis, the point $h(c)$ is marked, and the set $\vert h(x)-h(c)\vert \leq \epsilon$ is marked by the brackets. The arrows show how any point in $[c-\delta, c+\delta]$ on the x-axis is mapped to a point on the y-axis inside the set $[h(c)-\epsilon, h(c)+\epsilon]$.

Examine panel (b), which displays a discontinuous function $h(x)$. The same sets are marked on the axes as in panel (a). The arrows show that for points in $[c-\delta, c)$ on the x-axis are mapped to points on the y-axis outside the set $[h(c)-\epsilon, h(c)+\epsilon]$. This holds for any $\delta$ due to the discontinuity at $c$. This means that small changes in $x$ result in large changes in $h(x)$.

*[Figure 7.2: image not reproduced; see manuscript p. 156.]*

(a) Continuous     (b) Discontinuous

Figure 7.2: Continuity

**Note (addendum).** Mathematical completion: Negating `Definition 7.4`, discontinuity of $h : D \to ℝ$ at $c \in D$ requires only that there exist some $\epsilon _ {0} \gt 0$ such that for every ${\delta \gt 0}$ there is at least one $x \in D$ with $\vert x - c\vert \le \delta$ and $\vert h(x) - h(c)\vert \gt \epsilon _ {0}$; panel (b) illustrates the special case of a left jump discontinuity ($\lim _ {x \uparrow c} h(x) = L \ne h(c){}$), where choosing $\epsilon \in (0, \vert L - h(c)\vert)$ makes every $x \in [c - \delta, c)$ map outside $[h(c) - \epsilon, h(c) + \epsilon]$ for sufficiently small ${\delta \gt 0}$.

**Note.** Section 7.10 Continuous Mapping Theorem. Source passage: Ch_07/Ch_07.md, lines 272-276, 278-282; manuscript p. 155-156.
