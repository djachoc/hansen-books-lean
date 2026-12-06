[Probability and Statistics: records](../README.md) / [`ch12`](README.md)

### Procedure (12.5 combining minimization methods)

**Depends on:** Procedure (12.4 grid search for a minimizer), Procedure (12.4 golden-section search), Procedure (12.4 scalar Newton minimization)

**Statement.**
Minimization methods can be combined. A coarse grid search can be used to test out a criterion to get an initial sense of its shape. Golden search is useful to start iteration as it avoids shape assumptions. Iteration can switch to the Newton method when the bracket has been reduced to a region where the function is convex.

**Note (addendum).** Mathematical completion: Note two qualifications when hybridizing these methods: first, `Procedure (12.4 golden-section search)` still relies on unimodality on the active bracket to avoid discarding the global minimizer (so an initial coarse grid search must be fine enough to isolate a unimodal bracket around the global valley); second, as `Example (12.4 Newton minimization iterations)` shows at $x _ {1} = 4$ on the globally strictly convex function $f(x) = -\log(x) + x/2$, switching to undamped Newton on a convex bracket $[a _ {k}, b _ {k}]$ can still jump outside $[a _ {k}, b _ {k}]$ unless safeguarded (accepting the Newton or parabolic step only when it falls strictly inside $(a _ {k}, b _ {k})$ and reduces $f$, otherwise falling back to a golden-section or bisection step, as in Brent (1973)).

**Note.** Section 12.5 Failures of Minimization. Source passage: Ch_12/Ch_12.md, lines 370-370; manuscript p. 259.

**Note (references).** (1) Brent, Richard P. (1973): *Algorithms for Minimization without Derivatives*, Prentice-Hall. · [ISBN 0-13-022335-2](https://openlibrary.org/books/OL4739237M)
