[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition (13.17 uniform asymptotic size)

**Depends on:** Definition 13.9, Definition 13.10

**Statement.**
In practice, most econometric tests are asymptotic tests. While the size of a test may converge pointwise, it does not necessarily converge uniformly across the distributions in the null hypothesis. Consequently it is useful to define the **uniform asymptotic size** of a test as

$$
    \alpha=\limsup _ {n \rightarrow \infty} \sup _ {F _ {0} \in ℱ _ {0}} ℙ\left[\text { Reject } ℍ _ {0} \mid F _ {0}\right] .
$$

This is a stricter concept than the asymptotic size.

**Note (addendum).** Mathematical completion: Assuming $ℱ _ {0} \ne \emptyset$, for every $F^{\prime} \in ℱ _ {0}$ and $n \ge 1$ we have $ℙ[\text{Reject } ℍ _ {0} \mid F^{\prime}] \le \sup _ {F _ {0} \in ℱ _ {0}} ℙ[\text{Reject } ℍ _ {0} \mid F _ {0}]$; taking $\limsup _ {n \to \infty}$ and then $\sup _ {F^{\prime} \in ℱ _ {0}}$ proves the dominance inequality $\sup _ {F _ {0} \in ℱ _ {0}} \limsup _ {n \to \infty} ℙ[\text{Reject } ℍ _ {0} \mid F _ {0}] \le \limsup _ {n \to \infty} \sup _ {F _ {0} \in ℱ _ {0}} ℙ[\text{Reject } ℍ _ {0} \mid F _ {0}]$. Equivalently, choosing $F _ {0,n} \in ℱ _ {0}$ within ${1}/n$ of the $\text{finite-}n$ supremum yields the exact sequential "drifting-DGP" characterization (Andrews, Cheng, and Guggenberger (2020)) $\limsup _ {n \to \infty} \sup _ {F _ {0} \in ℱ _ {0}} ℙ _ {F _ {0}}[\psi _ {n} = 1] = \sup\lbrace\limsup _ {n \to \infty} ℙ _ {F _ {0,n}}[\psi _ {n} = 1] : \lbrace F _ {0,n}\rbrace _ {n \ge 1} \subseteq ℱ _ {0}\rbrace$, explaining why pointwise asymptotic size (`Definition 13.9`, `hansen_2022_econometrics :: Definition (9.3 asymptotic size)`) fails to imply uniform asymptotic size whenever sequences $F _ {0,n} \in ℱ _ {0}$ drift toward heavy-tailed skewness or near-singular denominators (and by the uniform duality proved in the remark to `Theorem 14.2`, whose printed statement is pointwise, test inversion yields uniform asymptotic coverage $1 - \alpha$ (resp. $\ge 1 - \alpha$) iff the tests have uniform asymptotic size $\alpha$ (resp. $\le \alpha$)).

**Note.** Section 13.17 Asymptotic Uniformity. Source passage: Ch_13/Ch_13.md, lines 736-742; manuscript p. 292-293.

**Note (references).** (1) Andrews, Donald W. K., Xu Cheng, and Patrik Guggenberger (2020): “Generic results for establishing the asymptotic size of confidence sets and tests,” *Journal of Econometrics*, 218, 496-531. · [DOI 10.1016/j.jeconom.2020.04.027](https://doi.org/10.1016/j.jeconom.2020.04.027) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
