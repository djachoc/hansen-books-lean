[Probability and Statistics: records](../README.md) / [`exercises_ch10`](README.md)

### Exercise 10.11

**Depends on:** Definition 10.6, Theorem 10.9

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 10.11** Take the Gamma model

$$
    f(x \mid \alpha, \beta)=\frac{\beta^{\alpha}}{\Gamma(\alpha)} x^{\alpha-1} e^{-\beta x}, \quad x\gt0 .
$$

Assume $\beta$ is known, so the only parameter to estimate is $\alpha$. Let $g(\alpha)=\log \Gamma(\alpha)$. Write your answers in terms of the derivatives $g^{\prime}(\alpha)$ and $g^{\prime \prime}(\alpha)$. (You need not get the closed form solution for these derivatives.)

(a) Calculate the information for $\alpha$.
(b) Using the general formula for the asymptotic distribution of the MLE to find the asymptotic distribution of $\sqrt{n}(\widehat{\alpha}-\alpha)$ where $\widehat{\alpha}$ is the MLE.
(c) Letting $V$ denote the asymptotic variance from part (b), propose an estimator $\widehat{V}$ for $V$.

**Note (addendum).** Mathematical completion (problem hypotheses): Assume ${\alpha \gt 0}$, ${\beta \gt 0}$, and an i.i.d. sample $X _ {1}, \dots, X _ {n}$ from $f(x \mid \alpha, \beta)$ on $x \gt 0$ (note also that $g''(\alpha) = \frac{d^{2}}{d\alpha^{2}}\log \Gamma(\alpha) \gt 0$ for all ${\alpha \gt 0}$, and if applying `Theorem 10.9` literally in part (b), restrict $\alpha$ to an arbitrary compact interval $[\underline{\alpha}, \overline{\alpha}] \subset (0, \infty)$ containing the true $\alpha$ in its interior).

**Note.** Section 10.21 Exercises. Source passage: Ch_10/Ch_10.md, lines 1398-1408; manuscript p. 223.
