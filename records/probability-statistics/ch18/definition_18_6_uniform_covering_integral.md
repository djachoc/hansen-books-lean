[Probability and Statistics: records](../README.md) / [`ch18`](README.md)

### Definition (18.6 uniform covering integral)

**Depends on:** Definition (18.4 Lr and Lr(Q) function norms), Definition 18.2, Definition 18.3

**Statement.**
Similarly, the uniform covering integral is

$$
    J _ {2}(\delta)=\int _ {0}^{\delta} \sqrt{\log N _ {2}(x)} d x=\int _ {0}^{\delta} \sqrt{\log \sup _ {Q} N _ {2}\left(x\Vert G\Vert _ {Q, 2}, Q\right)} d x.
$$

It is finite if the uniform covering numbers do not increase to infinity too quickly.
A sufficient condition for this is a polynomial rate $N _ {2}(\epsilon) \leq O\left(\epsilon^{-\rho}\right)$.

**Note (addendum).** Mathematical completion: Here $\sup _ {Q}$ is taken over all Borel (or finitely supported) probability measures $Q$ on $𝒳$ satisfying $0 \lt \Vert G\Vert _ {Q, 2} \lt \infty$. Because $d _ {Q, 2}(\theta, \theta _ {0}) \le \Vert g(\cdot, \theta)\Vert _ {Q, 2} + \Vert g(\cdot, \theta _ {0})\Vert _ {Q, 2} \le 2\Vert G\Vert _ {Q, 2}$ for every $\theta, \theta _ {0} \in \Theta$, a single open ball covers $\Theta$ for all $x \gt 2$, so $N _ {2}(x) = 1$ and $\log N _ {2}(x) = 0$ for $x \gt 2$; consequently $J _ {2}(\delta) = J _ {2}(\delta \wedge 2)$ is nondecreasing, concave, and uniformly bounded by $J _ {2}(2)$ on $[0, \infty)$, and $J _ {2}(\delta) \lt \infty$ for any ${\delta \gt 0}$ is equivalent to $J _ {2}(2) \lt \infty$ and implies $\lim _ {\delta \downarrow 0}J _ {2}(\delta) = 0$ by Theorem A.26.

**Note.** Section 18.6 Functional Central Limit Theory. Source passage: Ch_18/Ch_18.md, lines 264-271; manuscript p. 365.
