[Probability and Statistics: records](../README.md) / [`exercises_ch16`](README.md)

### Exercise 16.1

**Depends on:** Definition (16.7 proportionality to a density)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 16.1** Show equation (16.1). This is the same as showing that

$$
    \sqrt{\nu _ {1} v _ {2}} \phi\left(\nu _ {1}\left(x-\mu _ {1}\right)\right) \phi\left(\nu _ {2}\left(x-\mu _ {2}\right)\right)=c \sqrt{\bar{\nu}} \phi(\bar{\nu}(x-\bar{\mu}))
$$

where $c$ can depend on the parameters but not $x$.

**Referenced equations:**

$$
    \begin{aligned}
    \mathrm{N}\left(\mu _ {1}, 1 / \nu _ {1}\right) \times \mathrm{N}\left(\mu _ {2}, 1 / \nu _ {2}\right)
    & \propto \mathrm{N}(\bar{\mu}, 1 / \bar{\nu}) \cr
    \bar{\mu}
    & =\frac{\nu _ {1} \mu _ {1}+\nu _ {2} \mu _ {2}}{\nu _ {1}+\nu _ {2}} \cr
    \bar{\nu} & =\nu _ {1}+\nu _ {2} .
    \end{aligned}
    \qquad (16.1)
$$

**Note (printed slip).** The first radical contains a Latin $v _ 2$ for the second precision, denoted by the Greek $\nu _ 2$ in (16.1) and inside the second density.

**Note (addendum).** The exercise uses the precisions themselves inside the standard-normal densities. Under (16.1) the standardized arguments require the square roots of the precisions, so the displayed identity as printed is generally false for a constant independent of $x$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume $\mu _ {1}, \mu _ {2} \in ℝ$ and strictly positive precisions $\nu _ {1} \gt 0, \nu _ {2} \gt 0$ (so $\bar{\nu} = \nu _ {1} + \nu _ {2} \gt 0$, $\bar{\mu}$ avoids division by zero, and the $\mathrm{N}(\mu _ {i}, 1/\nu _ {i})$ Lebesgue densities $\sqrt{\nu _ {i}}\phi(\sqrt{\nu _ {i}}(x - \mu _ {i}))$ are well-defined for all $x \in ℝ$, with $c \gt 0$ independent of $x$).

**Note.** Asks for a proof of the normal product formula in (16.1), where $\bar{\mu}=(\nu _ 1\mu _ 1+\nu _ 2\mu _ 2)/(\nu _ 1+\nu _ 2)$, $\bar{\nu}=\nu _ 1+\nu _ 2$, and $\phi$ denotes the standard normal density. Section 16.14 Exercises. Source passage: Ch_16/Ch_16.md, lines 706-712; manuscript p. 334.
