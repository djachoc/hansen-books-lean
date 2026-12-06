[Econometrics: records](../README.md) / [`exercises_ch18`](README.md)

### Exercise 18.2

**Depends on:** Definition (18.2 difference and difference-in-difference estimators)

**Status.** UNVERIFIED. This is an unsolved source exercise. Do not use it as a proof step without supplying an argument.

**Statement.**
Exercise 18.2 In regression (18.1) with $T=2$ and $N=2$ suppose the time variable is omitted. Thus the estimating equation is

$$
    Y _ {i t}=\beta _ {0}+\beta _ {1} \mathit{State} _ {i}+\theta D _ {i t}+\varepsilon _ {i t} .
$$

where $D _ {i t}=\mathit{State} _ {i} \mathit{Time} _ {t}$ is the treatment indicator.

(a) Find an algebraic expression for the least squares estimator $\widehat{\theta}$.
(b) Show that $\widehat{\theta}$ is a function only of the treated sub-sample and is not a function of the untreated sub-sample.
(c) Is $\widehat{\theta}$ a difference-in-difference estimator?
(d) Under which assumptions might $\widehat{\theta}$ be an appropriate estimator of the treatment effect?

**Referenced equations:**

$$
    Y _ {i t}=\beta _ {0}+\beta _ {1} \mathit{State} _ {i}+\beta _ {2} \mathit{Time} _ {t}+\theta D _ {i t}+\varepsilon _ {i t} . \qquad (18.1)
$$

**Note (addendum).** Mathematical completion (problem hypotheses): Assume the $N = 2$ units comprise one untreated unit ($\mathit{State} _ {i} = 0$) and one treated unit ($\mathit{State} _ {i} = 1$) each observed at $\mathit{Time} _ {t} \in \lbrace0, 1\rbrace$ (or more generally cell counts satisfying $n _ {00} + n _ {01} \ge 1$, $n _ {10} \ge 1$, and $n _ {11} \ge 1$) so the ${3}$-column design matrix $(1, \mathit{State} _ {i}, D _ {it})$ has full column rank ${3}$ and $\widehat{\theta}$ is uniquely defined; in part (d), evaluate appropriateness with respect to causal identification / unbiasedness for the average treatment effect on the treated in a potential-outcomes model with finite first moments $𝔼\vert Y _ {it}(d)\vert \lt \infty$.

**Note.** Section 18.10 Exercises. Source passage: Ch_18/Ch_18.md, lines 345-356; manuscript p. 667.
