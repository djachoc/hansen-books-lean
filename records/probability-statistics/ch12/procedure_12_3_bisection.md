[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.3 bisection)

**Depends on:** Definition (12.3 root)

**Statement.**
**Bisection**. This method is appropriate for a function with a single root, and does not require $f(x)$ to be differentiable.

Let $[a, b]$ be an interval which includes $x _ {0}$ so that $f(a)$ and $f(b)$ have opposite signs. Let $c=(a+b) / 2$ be the midpoint of the bracket. Calculate $f(c)$. If $f(c)$ has the same sign as $f(a)$ then reset the bracket as $[c, b]$, otherwise reset the bracket as $[a, c]$. The reset bracket has one-half its former length. By iteration the bracket length is sequentially reduced until the desired precision is obtained. Precision is $(b-a) / 2^{N}$ where $N$ is the number of iterations.

The advantages of the bisection method is that it converges in a known number of steps, does not rely on a single starting value, does not use derivatives, and is robust to non-differentiable and nonmonotonic $f(x)$. A disadvantage is that it can take many iterations to converge.

**Note (addendum).** Mathematical completion: Continuity of $f$ on $[a, b]$ is an essential omitted hypothesis: without continuity, opposite endpoint signs $f(a)f(b) \lt 0$ need not imply a root, and even if a unique root exists in $[a, b]$ bisection can converge to a sign-changing jump discontinuity instead (for example, on $[-1, 2]$ let $f(x) = -1$ for $x \lt 0$, $f(x) = 1$ for $x \in [0, 1) \cup (1, 2]$, and $f(1) = 0$; then $f(-1)f(2) = -1 \lt 0$ and $x _ {0} = 1$ is the unique root, yet bisection converges to ${0 \ne 1}$). Conversely, when $f : [a, b] \to ℝ$ is continuous and $f(a)f(b) \lt 0$ (even if $f$ has multiple roots on $[a, b]$), induction preserves $f(a _ {n})f(b _ {n}) \le 0$ with $b _ {n} - a _ {n} = (b - a)/2^{n}$ (if $f(c _ {n}) = 0$, either halting immediately at $c _ {n}$ or applying the stated rule, which resets to $[a _ {n}, c _ {n}]$, retains $c _ {n}$), so $\bigcap _ {n=0}^{\infty}[a _ {n}, b _ {n}] = \lbrace x _ {\ast}\rbrace$ satisfies $f(x _ {\ast}) = 0$ by continuity (Apostol (1974, Theorem 4.30)) and the midpoint $(a _ {N} + b _ {N})/2$ approximates $x _ {\ast}$ within $(b - a)/2^{N+1}$.

**Note.** Section 12.3 Root Finding. Source passage: Ch_12/Ch_12.md, lines 212-216; manuscript p. 254.

**Note (references).** (1) Apostol, Tom M. (1974): *Mathematical Analysis*, Second Edition, Addison-Wesley. · [ISBN 0-201-00288-4](https://openlibrary.org/books/OL5291289M)
