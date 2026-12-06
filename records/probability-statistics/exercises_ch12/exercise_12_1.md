[Probability and Statistics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.1

**Depends on:** Procedure (12.3 Newton root finding), Procedure (12.3 bisection)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.1** Take the equation $f(x)=x^{2}+x^{3}-1$. Consider the problem of finding the root in $[0,1]$.

(a) Start with the Newton method. Find the derivative $f^{\prime}(x)$ and the iteration rule $x _ {i} \rightarrow x _ {i+1}$.

(b) Starting with $x _ {1}=1$, apply the Newton iteration to find $x _ {2}$.

(c) Make a second Newton step to find $x _ {3}$.

(d) Now try the bisection method. Calculate $f(0)$ and $f(1)$. Do they have opposite signs?

(e) Calculate two bisection iterations.

(f) Compare the Newton and bisection estimates for the root of $f(x)$.

**Note (addendum).** Mathematical completion (problem hypotheses): In part (a), the Newton iteration formula $x _ {i+1} = x _ {i} - f(x _ {i})/f^{\prime}(x _ {i})$ from `Procedure (12.3 Newton root finding)` is defined on $\lbrace x \in ℝ : f^{\prime}(x) \ne 0\rbrace$ (in particular avoiding points where $f^{\prime}(x) = 0$, though starting from $x _ {1} = 1$ stays on $(0, 1]$ where $f^{\prime} \gt 0$). In parts (e)–(f), `Procedure (12.3 bisection)` produces a nested interval bracket $[a _ {2}, b _ {2}]$ after two iterations rather than a single scalar iterate, so comparing the bisection and Newton estimates in part (f) requires specifying a point representative of $[a _ {2}, b _ {2}]$ (conventionally its midpoint $(a _ {2} + b _ {2})/2$, which minimizes worst-case error over the bracket).

**Note.** Section 12.10 Exercises. Source passage: Ch_12/Ch_12.md, lines 780-792; manuscript p. 269.
