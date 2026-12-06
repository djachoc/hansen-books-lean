[Probability and Statistics: records](../README.md) / [`ch14`](README.md)

### Theorem 14.1

**Depends on:** Definition (14.8 test inversion), Definition 14.3, Definition 13.6

**Regime.** The test has exact size alpha at every parameter value in the parameter space. No moment condition.

**Delivers.** Exact nominal coverage of the inverted test.

**Statement.**
**Theorem 14.1** If $T(\theta)$ has exact size $\alpha$ for all $\theta \in \Theta$ then $C$ is a $1-\alpha$ confidence interval for $\theta$.

**Proof.**
To prove these results, let $\theta _ {0}$ be the true value of $\theta$.
For the first theorem, notice that

$$
    \begin{aligned}
    ℙ\left[\theta _ {0} \in C\right] & =ℙ\left[T\left(\theta _ {0}\right) \leq c\right] \cr
    & =1-ℙ\left[T\left(\theta _ {0}\right)\gt c\right] \cr
    & \geq 1-\alpha
    \end{aligned}
$$

where the final equality holds if $T\left(\theta _ {0}\right)$ has exact size $\alpha$. Thus $C$ is a confidence interval.

**Note (addendum).** Mathematical completion: Make explicit nuisance parameters, exact vs. conservative duality, and false-coverage power duality (Neyman (1937); Lehmann and Romano (2005, Theorem 3.5.1); `hansen_2022_econometrics :: Result (9.19 coverage of an inverted test)`): Let $ℱ$ be the statistical model with parameter functional $\theta : ℱ \to \Theta$ and null fibers $ℱ _ {\theta _ {0}} = \lbrace F \in ℱ : \theta(F) = \theta _ {0}\rbrace$, and assume $\omega \mapsto T(\theta _ {0}, \omega)$ is measurable for each $\theta _ {0} \in \Theta$ (allowing $c = c(\theta _ {0}){}$). From the exact samplewise identity $\lbrace\theta _ {0} \in C\rbrace = \lbrace T(\theta _ {0}) \le c(\theta _ {0})\rbrace = \lbrace T(\theta _ {0}) \gt c(\theta _ {0})\rbrace^{c}$, `Theorem 1.2` gives $ℙ _ {F}[\theta _ {0} \in C] = 1 - ℙ _ {F}[T(\theta _ {0}) \gt c(\theta _ {0})]$ for every $F \in ℱ$ and $\theta _ {0} \in \Theta$. Consequently: (i) when each null $ℍ _ {0}(\theta _ {0}) : \theta(F) = \theta _ {0}$ is simple ($ℱ _ {\theta _ {0}} = \lbrace F _ {\theta _ {0}}\rbrace$, `Definition 13.3`) with exact size $ℙ _ {F _ {\theta _ {0}}}[T(\theta _ {0}) \gt c(\theta _ {0})] = \alpha$ (`Definition 13.6`), exact equality $ℙ _ {F _ {\theta _ {0}}}[\theta _ {0} \in C] = 1 - \alpha$ holds across all $\theta _ {0} \in \Theta$ (`Definition 14.3` and uniform coverage $1 - \alpha$ in `Definition 14.7`); (ii) when nuisance parameters make $ℱ _ {\theta _ {0}}$ composite (`Definition 13.4`) and the test controls uniform size $\sup _ {F \in ℱ _ {\theta _ {0}}} ℙ _ {F}[T(\theta _ {0}) \gt c(\theta _ {0})] \le \alpha$ (`Definition 13.10`), the proof's third line $ℙ _ {F}[\theta(F) \in C] \ge 1 - \alpha$ holds uniformly over $F \in ℱ$ (with exact equality at every $F$ iff $T(\theta _ {0})$ is similar/pivotal at level $\alpha$ on each fiber $ℱ _ {\theta _ {0}}$); and (iii) for every false parameter value $\theta _ {1} \ne \theta(F)$, probability of false coverage equals Type II error, $ℙ _ {F}[\theta _ {1} \in C] = 1 - ℙ _ {F}[T(\theta _ {1}) \gt c(\theta _ {1})]$ (so inverting UMP / UMP unbiased tests yields uniformly most accurate / UMA unbiased confidence sets; Lehmann and Romano (2005, Theorem 3.5.1)). Finally, $C$ is a confidence set in $\Theta$, and is an interval $[L, U]$ (`Definition 14.1`) only when $\lbrace\theta \in \Theta : T(\theta) \le c(\theta)\rbrace$ is a bounded closed interval.

**Note.** The two theorems share a setup and a probability identity. The first argument ends at the sentence immediately before “For the second theorem”. Section 14.8 Confidence Intervals by Test Inversion. Source passage: Ch_14/Ch_14.md, lines 238-238; proof lines 242-253; manuscript p. 300.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X) (3) Neyman, Jerzy (1937): “Outline of a theory of statistical estimation based on the classical theory of probability,” *Philosophical Transactions of the Royal Society of London, Series A*, 236, 333-380. · [DOI 10.1098/rsta.1937.0005](https://doi.org/10.1098/rsta.1937.0005)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L22-L50). Also: [`theorem_14_1_uniform`](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L76-L124), [`theorem_14_1_uniform_exact`](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L126-L141), [`theorem_14_1_nuisance`](../../../lean/Hansen_PSE/Ch14/TestInversionAndUniform.lean#L52-L74)
