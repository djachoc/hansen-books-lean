[Probability and Statistics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.2

**Depends on:** Definition (14.8 test inversion), Definition 14.5, Definition 13.9

**Regime.** The test has asymptotic size alpha at every parameter value in the parameter space. No moment condition.

**Delivers.** Asymptotic nominal coverage of the inverted test.

**Statement.**
**Theorem 14.2** If $T(\theta)$ has asymptotic size $\alpha$ for all $\theta \in \Theta$ then $C$ is a $1-\alpha$ asymptotic confidence interval for $\theta$.

**Proof.**
To prove these results, let $\theta _ {0}$ be the true value of $\theta$.

$$
    \begin{aligned}
    ℙ\left[\theta _ {0} \in C\right] & =ℙ\left[T\left(\theta _ {0}\right) \leq c\right] \cr
    & =1-ℙ\left[T\left(\theta _ {0}\right)\gt c\right] \cr
    & \geq 1-\alpha
    \end{aligned}
$$

For the second theorem, apply limits to the second line above. This has the limit on the third line if $T\left(\theta _ {0}\right)$ has asymptotic size $\alpha$. Thus $C$ is an asymptotic confidence interval.

**Note (addendum).** Mathematical completion (valid proof of Theorem 14.2 via liminf/limsup duality): The printed argument says 'apply limits to the second line', implicitly assuming the ordinary limit $\lim _ {n \to \infty} ℙ[T _ {n}(\theta _ {0}) \gt c _ {n}]$ exists. No limit-existence assumption is needed (`hansen_2022_econometrics :: Result (9.19 coverage of an inverted test)`): fix any true distribution $F _ {0} \in ℱ$ with $\theta(F _ {0}) = \theta _ {0}$, where `Definition 13.9` defines pointwise asymptotic size via the limit superior $\limsup _ {n \to \infty} ℙ _ {F _ {0}}^{(n)}[T _ {n}(\theta _ {0}) \gt c _ {n}(\theta _ {0})] = \alpha$, while `Definition 14.4` defines pointwise asymptotic coverage via the limit inferior. Applying the exact real-analysis identity $\liminf _ {n \to \infty}(1 - a _ {n}) = 1 - \limsup _ {n \to \infty} a _ {n}$ to $a _ {n} := ℙ _ {F _ {0}}^{(n)}[T _ {n}(\theta _ {0}) \gt c _ {n}(\theta _ {0})] \in [0, 1]$ (since $\inf _ {k \ge n}(1 - a _ {k}) = 1 - \sup _ {k \ge n} a _ {k}$ for every $n \ge 1$) yields $\liminf _ {n \to \infty} ℙ _ {F _ {0}}^{(n)}[\theta _ {0} \in C _ {n}] = \liminf _ {n \to \infty}(1 - a _ {n}) = 1 - \limsup _ {n \to \infty} a _ {n} = 1 - \alpha$ (or $\ge 1 - \alpha$ when composite-null nuisance fibers $ℱ _ {\theta _ {0}}$ satisfy $\limsup _ {n \to \infty}\sup _ {F \in ℱ _ {\theta _ {0}}}ℙ _ {F}^{(n)}[T _ {n}(\theta _ {0}) \gt c _ {n}(\theta _ {0})] \le \alpha$ as in `Definition (13.17 uniform asymptotic size)`). Crucially, pointwise asymptotic size $\alpha$ for each $\theta _ {0} \in \Theta$ delivers only pointwise asymptotic coverage (`Definition 14.5`), not uniform asymptotic coverage (`Definition 14.9`): applying $\inf _ {F \in ℱ}(1 - b _ {n}(F)) = 1 - \sup _ {F \in ℱ} b _ {n}(F)$ at each $n$ before taking $\liminf _ {n \to \infty}$ gives the exact uniform duality $\liminf _ {n \to \infty} \inf _ {F \in ℱ} ℙ _ {F}^{(n)}[\theta(F) \in C _ {n}] = 1 - \limsup _ {n \to \infty} \sup _ {F \in ℱ} ℙ _ {F}^{(n)}[T _ {n}(\theta(F)) \gt c _ {n}(\theta(F))]$, so $C _ {n}$ has asymptotic uniform coverage $1 - \alpha$ (resp. $\ge 1 - \alpha$) over $ℱ$ if and only if the test family has uniform asymptotic size $\alpha$ (resp. $\le \alpha$) over $ℱ$.

**Note.** The book proves Theorems 14.1 and 14.2 together in the running text after the two statements. The proof shown here keeps the shared opening sentence and display, then the paragraph for the second theorem, which applies limits to the second line of that display. Section 14.8 Confidence Intervals by Test Inversion. Source passage: Ch_14/Ch_14.md, lines 240-240; proof lines 242-242, 245-251, 255-255; manuscript p. 300.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L169-L202). Also: [`theorem_14_2_uniform`](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L227-L292), [`theorem_14_2_ennreal`](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L204-L225)
