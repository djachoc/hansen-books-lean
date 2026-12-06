[Probability and Statistics: records](../README.md) / [`examples_ch18`](README.md)

### Example (18.4 power function bracketing)

**Depends on:** Definition (18.4 Lr and Lr(Q) parameter distances), Definition (18.4 bracket and bracket cover), Definition 18.4

**Statement.**
Bracketing is illustrated in Figure 18.5. Displayed is the region $[0,1]^{2}$. Consider the function $g(x, \theta)=$ $x^{\theta}$ with $X \sim U[0,1]$. Displayed is the function $g(x, \theta)$ for seven values of $\theta$. The values have been selected so that the $L _ {2}$ distance is equal between each neighboring pair. Thus the region between the lowest and highest functions contains six brackets.

**Note (addendum).** Mathematical completion: Assume $0 \le \theta _ {0} \lt \theta _ {1} \lt \dots \lt \theta _ {6} \lt \infty$ (with $0^{0} := 1$). Because $\theta \mapsto x^{\theta}$ is nonincreasing on $x \in [0, 1]$, each parameter subinterval $[\theta _ {j-1}, \theta _ {j}]$ ($j = 1, \dots, 6$) is covered by the order-reversed bracket $[\ell _ {j}, u _ {j}] = [x^{\theta _ {j}}, x^{\theta _ {j-1}}]$. Under $X \sim \mathrm{Uniform}[0, 1]$, direct integration gives the exact squared $L _ {2}$ bracket width $\Vert x^{\theta _ {j-1}} - x^{\theta _ {j}}\Vert _ {2}^{2} = \int _ {0}^{1}(x^{2\theta _ {j-1}} - 2x^{\theta _ {j-1}+\theta _ {j}} + x^{2\theta _ {j}})\thinspace dx = \frac{1}{2\theta _ {j-1}+1} - \frac{2}{\theta _ {j-1}+\theta _ {j}+1} + \frac{1}{2\theta _ {j}+1} = \frac{2(\theta _ {j} - \theta _ {j-1})^{2}}{(2\theta _ {j-1}+1)(\theta _ {j-1}+\theta _ {j}+1)(2\theta _ {j}+1)}$; since $t \mapsto \Vert x^{\theta _ {j-1}} - x^{t}\Vert _ {2}$ is continuous and strictly increasing on $[\theta _ {j-1}, \infty)$, the Intermediate Value Theorem yields unique grid points with equal neighboring $L _ {2}$ widths (moreover, writing $u(\theta) = (2\theta + 1)^{-1/2} \in (0, 1]$ gives $\Vert x^{\theta _ {j-1}} - x^{\theta _ {j}}\Vert _ {2} \le \sqrt{2}(u(\theta _ {j-1}) - u(\theta _ {j}))$, which bounds $N _ {[]}(\epsilon, L _ {2})$ at rate $O(\epsilon^{-1})$ even on $[0, \infty){}$).

**Note.** Section 18.4 Packing, Covering, and Bracketing Numbers. Source passage: Ch_18/Ch_18.md, lines 144-144; manuscript p. 361.
