[Probability and Statistics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.6 trust-region iterations)

**Depends on:** Procedure (12.6 trust-region size update), Example (12.6 scaled t likelihood grid), Procedure (12.4 backtracking)

**Statement.**
To illustrate, Figure 12.5(b) displays a trust region convergence sequence using the negative scaled student t log likelihood from a difficult starting value ( $r=18, v=0.15$ ) where the log-likelihood is highly non-convex. We set the scaling matrix $𝑫$ so that the trust regions have similar scales with respect to the displayed graph, and set the initial trust region constant so that the radius corresponds to one unit in $r$. The trust regions are shown by the circles, with arrows indicating the iteration steps. The iteration sequence moves in the direction of steepest descent, and the trust region constant doubles with each iteration for five iterations until the iteration is close to the global optimum. The first five iterations are constrained with the minimum obtained on the boundary of the trust region. The sixth iteration is an interior solution, with the step selected by backtracking with $\alpha=1 / 8$. The final two iterations are regular Newton steps. The global minimum is found at the eighth iteration.

**Note (addendum).** Mathematical completion: On the initial strongly constrained steps where $\alpha _ {i} \gg \Vert 𝑫^{-1/2}𝑯 _ {i}𝑫^{-1/2}\Vert _ {\mathrm{op}}$, expanding $(𝑰 _ {m} + \alpha _ {i}^{-1}𝑫^{-1}𝑯 _ {i})^{-1}$ shows that the trust-region step $p _ {i} = -(𝑯 _ {i} + \alpha _ {i}𝑫)^{-1}g _ {i} = -\alpha _ {i}^{-1}𝑫^{-1}g _ {i} + O(\alpha _ {i}^{-2})$ aligns closely with the $𝑫$-scaled steepest-descent direction $-𝑫^{-1}g _ {i}$ (which appears as Euclidean steepest descent in the rescaled plot coordinates where the $𝑫$-ellipses (12.5) are circles). Note also that selecting step 6 via backtracking ($\alpha = 1/8$) reflects a hybrid trust-region/line-search implementation, since a pure trust-region algorithm (`Procedure (12.6 trust-region size update)`) handles an over-stepping interior Newton candidate by rejecting the candidate and shrinking $\Delta _ {i}$.

**Note.** The criterion is the scaled t negative log likelihood in the wage-grid example. Section 12.6 Minimization in Multiple Dimensions. Source passage: Ch_12/Ch_12.md, lines 591-591; manuscript p. 264.
