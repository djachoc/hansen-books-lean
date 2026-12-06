<!-- Source: Hansen, Bruce E. (2022). Probability and Statistics for Economists. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23594-3 — exercises_ch12.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 4 entries (4 Exercise); 4 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xvi + 383 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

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

---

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

---

### Exercise 12.3

**Depends on:** Result (12.4 golden-section bracket length)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.3** A parameter $p$ lies in the interval [0, 1]. If you use Golden Section search to find the minimum of the log-likelihood function with 0.01 accuracy, how many search iterations are required?

**Note (addendum).** Mathematical completion (problem hypotheses): Well-posedness requires assuming that the minimized objective (conventionally the *negative* log-likelihood, or minus a unimodal log-likelihood) is strictly unimodal on $[0, 1]$ and finite at all interior golden-section evaluation points in $(0, 1)$ (skipping step 2's endpoint evaluations if the log-likelihood diverges at $p \in \lbrace0, 1\rbrace$). Following `Result (12.4 golden-section bracket length)`, \"0.01 accuracy\" refers to finding the smallest integer number $N \ge 1$ of bracket-reduction iterations (steps 3–4) such that the final bracket width satisfies $(b - a)\varphi^{-N} \le 0.01$ (note that midpoint error is bounded by $\frac{1}{2}(b - a)\varphi^{-N}$, and $N$ bracket reductions use $N + 2$ interior function evaluations).

**Note.** Section 12.10 Exercises. Source passage: Ch_12/Ch_12.md, lines 808-808; manuscript p. 269.

---

### Exercise 12.4

**Depends on:** Result (12.8 principle of nested minimization)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 12.4** Take the function $f(x, y)=-x^{3} y+\frac{1}{2} y^{2} x^{2}+x^{4}-2 x$. You want to find the joint minimizer ( $x _ {0}, y _ {0}$ ) over $x \geq 0, y \geq 0$.

(a) Try nested minimization. Given $x$, find the minimizer of $f(x, y)$ over $y$. Write this solution as $y(x)$.

(b) Substitute $y(x)$ into $f(x, y)$. Find the minimizer $x _ {0}$.

(c) Find $y _ {0}$.

**Note (addendum).** Mathematical completion (problem hypotheses): In part (a), the inner minimization over $y$ for a given $x \ge 0$ (`Result (12.8 principle of nested minimization)`) inherits the non-negativity constraint $y \ge 0$. Note also a boundary degeneracy at $x = 0$: since $f(0, y) = 0$ for every $y \ge 0$, $\mathop{\mathrm{argmin}}\nolimits _ {y \ge 0}f(0, y) = [0, \infty)$ is set-valued rather than a unique scalar $y(0)$, whereas $y(x)$ is uniquely determined for every $x \gt 0$ and any selection $y(0) \ge 0$ (such as the continuous limit as $x \downarrow 0$) produces the same concentrated objective value $f^{\ast}(0) = \min _ {y \ge 0}f(0, y) = 0$ in part (b).

**Note.** Section 12.10 Exercises. Source passage: Ch_12/Ch_12.md, lines 810-816; manuscript p. 269-270.
