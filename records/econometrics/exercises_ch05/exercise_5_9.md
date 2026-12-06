[Econometrics: records](../README.md) / [`exercises_ch05`](README.md)

### Exercise 5.9

**Depends on:** Definition (5.10 confidence interval and coverage probability), Theorem 5.11

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 5.9** Let $\widehat{C} _ {\beta}=[L, U]$ be a $1-\alpha$ confidence interval for $\beta$, and consider the transformation $\theta=g(\beta)$ where $g(\cdot)$ is monotonically increasing. Consider the confidence interval $\widehat{C} _ {\theta}=[g(L), g(U)]$ for $\theta$. Show that $ℙ\left[\theta \in \widehat{C} _ {\theta}\right]=ℙ\left[\beta \in \widehat{C} _ {\beta}\right]$. Use this result to develop a confidence interval for $\sigma$.

**Note (addendum).** Mathematical completion (problem hypotheses): Interpret "monotonically increasing" as **strictly increasing** ($u \lt v \implies g(u) \lt g(v)$, `StrictMono` in `Mathlib`; for a merely nondecreasing constant function $g(u) \equiv c$, $\widehat{C} _ {\theta} = [c, c]$ gives $ℙ[\theta \in \widehat{C} _ {\theta}] = 1 \ne 1 - \alpha$) on an interval domain $D \subseteq ℝ$ containing $\beta$ and satisfying $ℙ(L \in D,\thinspace U \in D,\thinspace L \le U) = 1$; for the application to $\sigma = \sqrt{\sigma^{2}}$ via `Theorem 5.11`, assume $n \gt k \ge 1$, ${\sigma \gt 0}$, $\alpha \in (0, 1)$, and $ℙ(\mathop{\mathrm{rank}}\nolimits(𝑿) = k) = 1$ with $D = [0, \infty)$.

**Note.** Section 5.15 Exercises. Source passage: Ch_05/Ch_05.md, lines 729-729; manuscript p. 154.
