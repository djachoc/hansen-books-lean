[Probability and Statistics: records](../README.md) / [`ch14`](README.md)

### Definition 14.7

**Depends on:** Definition 14.6

**Statement.**
**Definition 14.7** A $1-\alpha$ **uniform confidence interval** for $\theta$ is an interval estimator $C$ with uniform coverage probability $1-\alpha$.

**Note (addendum).** Mathematical completion: Implicitly assumes $\alpha \in (0, 1)$ and $ℱ \ne \varnothing$. As in `Definition 14.3`, exact equality $\inf _ {F \in ℱ} ℙ _ {F}[\theta(F) \in C] = 1 - \alpha$ is attained when coverage is calibrated via a continuous distribution-free pivot over $ℱ$ (as in `Result (14.10 uniform Student interval under normal sampling)`) or when worst-case coverage hits $1 - \alpha$ without slack, whereas standard mathematical statistics (Lehmann and Romano (2005, Section 3.5); van der Vaart (1998, Section 15.1)) more generally defines a $\text{level-}(1 - \alpha)$ uniform confidence set conservatively by $\inf _ {F \in ℱ} ℙ _ {F}[\theta(F) \in C] \ge 1 - \alpha$.

**Note.** Section 14.10 Uniform Confidence Intervals. Source passage: Ch_14/Ch_14.md, lines 313-313; manuscript p. 302.

**Note (references).** (1) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X) (2) van der Vaart, Aad W. (1998): *Asymptotic Statistics*, Cambridge University Press. · [DOI 10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256)
