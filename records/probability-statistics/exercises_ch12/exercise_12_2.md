[Probability and Statistics: records](../README.md) / [`exercises_ch12`](README.md)

### Exercise 12.2

**Depends on:** Procedure (12.4 scalar Newton minimization), Procedure (12.4 golden-section search)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.2** Take the equation $f(x)=x-2 x^{2}+\frac{1}{4} x^{4}$. Consider the problem of finding the minimum over $x \geq 1$.

(a) For what values of $x$ is $f(x)$ convex?

(b) Find the Newton iteration rule $x _ {i} \rightarrow x _ {i+1}$.

(c) Using the starting value $x _ {1}=1$ calculate the Newton iteration $x _ {2}$.

(d) Consider Golden Section search. Start with the bracket $[a, b]=[1,5]$. Calculate the intermediate points $c$ and $d$.

(e) Calculate $f(x)$ at $a, b, c, d$. Does the function satisfy $f(a)\gt f(c)$ and $f(d)\lt f(b)$ ?

(f) Given these calculations, find the updated bracket.

**Note (addendum).** Mathematical completion (problem hypotheses): Two procedural conventions affect formalization of parts (b)–(c) and (f): first, `Procedure (12.4 scalar Newton minimization)` states both the standard Newton update $x _ {i+1} = x _ {i} - f^{\prime}(x _ {i})/f^{\prime\prime}(x _ {i})$ and the absolute-curvature modification $x _ {i+1} = x _ {i} - f^{\prime}(x _ {i})/\vert f^{\prime\prime}(x _ {i})\vert$ (defined where $f^{\prime\prime}(x _ {i}) \ne 0$), which yield different iterates $x _ {2}$ whenever $f^{\prime\prime}(x _ {1}) \lt 0$ (and neither rule directly enforces the domain constraint $x \ge 1$); second, if the step 2 endpoint check $f(a) \gt f(c)$ in `Procedure (12.4 golden-section search)` fails on $[a, b] = [1, 5]$, step 2(a) cannot widen the bracket below $a = 1$ under $x \ge 1$, so part (f) implicitly proceeds directly to steps 3–4 (comparing $f(c)$ with $f(d)$ to update $[1, 5]$, which remains valid whenever $f$ is strictly unimodal on $[1, 5]$).

**Note.** Parts (b)–(c) ask for the Newton rule, while parts (d)–(f) use the golden-section bracket and endpoint checks. Section 12.10 Exercises. Source passage: Ch_12/Ch_12.md, lines 794-806; manuscript p. 269.
