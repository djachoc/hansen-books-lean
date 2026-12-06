[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.4 golden-section search)

**Depends on:** Definition (12.4 minimizer)

**Statement.**
**Golden-Section Search**. Golden-section search is designed for unimodal functions $f(x)$.

Section search is a generalization of the bisection rule. The idea is to bracket the minimum, evaluate the function at two intermediate points, and move the bracket so that it brackets the lowest intermediate points. Golden-section search makes clever use of the "golden ratio" $\varphi=(1+\sqrt{5}) / 2 \simeq 1.62$ to select the intermediate points so that the relative spacing between the brackets and intermediate points are preserved across iterations, thus reducing the number of function evaluations.

1. Start with a bracket $[a, b]$ which contains $x _ {0}$.

    (a) Compute $c=b-(b-a) / \varphi$.

    (b) Compute $d=a+(b-a) / \varphi$.

    (c) Compute $f(c)$ and $f(d)$.

    (d) These points (by construction) satisfy $a\lt c\lt d\lt b$.
2. Check if $f(a)\gt f(c)$ and $f(d)\lt f(b)$. These inequalities should hold if $[a, b]$ brackets $x _ {0}$ and $f(x)$ is unimodal.

    (a) If these inequalities do not hold, increase the bracket $[a, b]$. If the bracket cannot be further increased, either try a different (reduced) bracket or switch to an alternative method. Return to step 1.
3. Check whether $f(c)\lt f(d)$ or $f(c)\gt f(d)$. If $f(c)\lt f(d)$ :

    (a) Reset the bracket as $[a, d]$.

    (b) Rename $d$ as $b$ and drop the old $b$.

    (c) Rename $c$ as $d$.

    (d) Compute a new $c=b-(b-a) / \varphi$.

    (e) Compute $f(c)$.
4. Otherwise, if $f(c)\gt f(d)$ :

    (a) Reset the bracket as $[c, b]$.

    (b) Rename $c$ as $a$ and drop the old $a$.

    (c) Rename $d$ as $c$.

    (d) Compute a new $d=a+(b-a) / \varphi$.

    (e) Compute $f(d)$.
5. Iterate 3\&4 until convergence. Convergence obtains when $\vert b-a\vert$ is smaller than a pre-determined threshold.

The advantages of golden-section search are that it does not require derivatives and is relatively robust to the shape of $f(x)$. The main disadvantage is that it will take many iterations to converge if the initial bracket is large.

**Note (addendum).** Step 2 says unimodality and a bracket containing the minimizer should give both endpoint inequalities. A unimodal quadratic with its minimum sufficiently near the left endpoint can have a smaller value there than at c, even with an interior minimum.

**Note (addendum).** Mathematical completion: Since $\varphi = (1 + \sqrt{5})/2 \in (1, 2)$, we have $1 - \varphi^{-1} = (3 - \sqrt{5})/2 \lt (\sqrt{5} - 1)/2 = \varphi^{-1}$, verifying $a \lt c \lt d \lt b$ in step 1(d) whenever $a \lt b$. Preservation of the global minimizer $x _ {0} \in [a, b]$ across steps 3–4 requires $f$ to be *strictly unimodal* (strictly quasiconvex with unique minimizer $x _ {0}$, meaning strictly decreasing on $[a, x _ {0}]$ and strictly increasing on $[x _ {0}, b]$): if $f(c) \lt f(d)$, then $x _ {0} \lt d$ (since $x _ {0} \ge d$ would imply $f(c) \gt f(d)$ by strict decrease on $[a, x _ {0}]$), so $x _ {0} \in [a, d]$; symmetrically $f(c) \gt f(d)$ implies $x _ {0} \in [c, b]$. Steps 3–4 also omit the tie case $f(c) = f(d)$ (which occurs on step 1 for $f(x) = (x - \frac{a + b}{2})^{2}$): under strict unimodality, $f(c) = f(d)$ forces $x _ {0} \in (c, d) \subset [a, d] \cap [c, b]$, so breaking ties toward either $[a, d]$ or $[c, b]$ validly retains $x _ {0}$, whereas on functions with flat plateaus a tie can discard a narrow minimum. Among all sequential derivative-free algorithms for unimodal minimization (used in econometrics for scalar bandwidth or penalty selection, cf. `hansen_2022_econometrics :: Definition (29.5 cross-validation ridge estimator)`), golden-section search is the stationary limit of Kiefer (1953) minimax-optimal Fibonacci search.

**Note.** Section 12.4 Minimization in One Dimension. Source passage: Ch_12/Ch_12.md, lines 308-346, 350-350; manuscript p. 256-257.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Kiefer, Jack (1953): “Sequential minimax search for a maximum,” *Proceedings of the American Mathematical Society*, 4, 502-506. · [DOI 10.1090/s0002-9939-1953-0055639-3](https://doi.org/10.1090/s0002-9939-1953-0055639-3)
