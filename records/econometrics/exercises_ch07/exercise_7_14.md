[Econometrics: records](../README.md) / [`exercises_ch07`](README.md)

### Exercise 7.14

**Depends on:** Definition (7.10 plug-in parameter transformation), Definition (7.11 asymptotic standard error), Definition (7.13 conventional asymptotic confidence interval)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
**Exercise 7.14** Take the model

$$
    \begin{aligned}
    Y & =X _ {1} \beta _ {1}+X _ {2} \beta _ {2}+e \cr
    𝔼[X e] & =0
    \end{aligned}
$$

with both $\beta _ {1} \in ℝ$ and $\beta _ {2} \in ℝ$, and define the parameter $\theta=\beta _ {1} \beta _ {2}$.

(a) What is the appropriate estimator $\widehat{\theta}$ for $\theta$ ?

(b) Find the asymptotic distribution of $\widehat{\theta}$ under standard regularity conditions.

(c) Show how to calculate an asymptotic $95 {\char"25}$ confidence interval for $\theta$.

**Note (addendum).** Mathematical completion (problem hypotheses): Under "standard regularity conditions" in parts (b)–(c), include i.i.d. observations $(Y _ {i}, X _ {1i}, X _ {2i}) _ {i=1}^{n}$ satisfying `Assumption 7.2` on $X = (X _ {1}, X _ {2})'$ together with $(\beta _ {1}, \beta _ {2}) \ne (0, 0)$ and $(\beta _ {2}, \beta _ {1})𝑽 _ {\beta}(\beta _ {2}, \beta _ {1})' \gt 0$ (`Assumptions 7.3` and `7.4`; at $\beta _ {1} = \beta _ {2} = 0$ the first-order gradient vanishes and the normal-approximation interval in (c) loses first-order validity).

**Note.** Section 7.22 Exercises. Source passage: Ch_07/Ch_07.md, lines 1485-1500; manuscript p. 192.
