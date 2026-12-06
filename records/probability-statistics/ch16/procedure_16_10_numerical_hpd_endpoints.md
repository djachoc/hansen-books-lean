[Probability and Statistics: records](../README.md) / [`ch16`](README.md)

### Procedure (16.10 numerical HPD endpoints)

**Depends on:** Definition 16.2

**Statement.**
HPD intervals are constructed as level sets of the (marginal) posterior. Given a posterior density $\pi(\theta \mid X)$, a $1-\eta$ HPD interval $C=[L, U]$ satisfies $\pi(L \mid X)=\pi(U \mid X)$ and $\int _ {L}^{U} \pi(\theta \mid X) d \theta=1-\eta$. In most cases there is no algebraic formula for the credible interval. However it can be found numerically by solving the following equation. Let $F(\theta), f(\theta)$, and $Q(\eta)$ denote the posterior distribution, density, and quantile functions. The lower endpoint $L$ solves the equation

$$
    f(L)-f(Q(1-\eta+F(L)))=0 .
$$

Given $L$ the upper endpoint is $U=Q(1-\eta+F(L))$.

**Note (addendum).** Mathematical completion: Both the equal-height condition $f(L) = f(U)$ and the scalar root-finding equation $g(L) := f(L) - f(Q(1 - \eta + F(L))) = 0$ require explicit regularity conditions: (1) for $1 - \eta + F(L)$ to lie in the domain $(0, 1)$ of $Q = F^{-1}$ ($\eta \in (0, 1){}$), $L$ must be restricted to $\lbrace L : 0 \lt F(L) \lt \eta\rbrace$, i.e., $a \lt L \lt Q(\eta)$ (with boundary limits $L = a$ or $L = Q(\eta)$ checked separately); (2) $f(L) = f(U)$ fails when the mode lies on a finite support boundary (for example, if $\theta \mid X \sim \mathop{\mathrm{Exp}}\nolimits(1)$ on $[0, \infty)$ with $f(\theta) = e^{-\theta}$, the unique $1 - \eta$ HPD interval is $C = [0, -\log \eta]$, where $f(0) = 1 \gt \eta = f(-\log \eta){}$); and (3) if $f$ is continuous and strictly unimodal on an open interval $(a, b) \subseteq (-\infty, \infty)$ (strictly increasing on $(a, m)$ and strictly decreasing on $(m, b)$ with $\lim _ {\theta \downarrow a} f(\theta) = \lim _ {\theta \uparrow b} f(\theta) = 0$), then $F$ is continuous and strictly increasing on $(a, b)$ with continuous inverse $Q = F^{-1}$, and setting $U(L) := Q(1 - \eta + F(L))$, $a _ {\ast} := Q(\max(0, F(m) + \eta - 1))$ (taking $Q(0) := a$), and $b _ {\ast} := \min(m, Q(\eta))$ gives $a \le a _ {\ast} \lt b _ {\ast} \le Q(\eta)$: on $(a, a _ {\ast}]$ we have $L \lt U(L) \le m$ so $g(L) \lt 0$, on $[b _ {\ast}, Q(\eta))$ we have $m \le L \lt U(L)$ so $g(L) \gt 0$, and on $(a _ {\ast}, b _ {\ast})$ we have $L \lt m \lt U(L)$ so $L \mapsto f(L)$ is strictly increasing while $L \mapsto f(U(L))$ is strictly decreasing, making $g(L)$ continuous and strictly increasing on $(a _ {\ast}, b _ {\ast})$ from $\lim _ {L \downarrow a _ {\ast}} g(L) \lt 0$ to $\lim _ {L \uparrow b _ {\ast}} g(L) \gt 0$ and guaranteeing a unique root $L^{\ast} \in (a _ {\ast}, b _ {\ast}) \subseteq (a, Q(\eta))$ by the Intermediate Value Theorem.

**Note.** Section 16.10 Credible Sets. Source passage: Ch_16/Ch_16.md, lines 501-507; manuscript p. 328.
