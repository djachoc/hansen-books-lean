[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition 13.9

**Depends on:** Definition 13.6

**Statement.**
**Definition 13.9** The **asymptotic size** of a test is the limiting probability of a Type I error as $n \rightarrow \infty$

$$
    \alpha=\limsup _ {n \rightarrow \infty} ℙ\left[\text { Reject } ℍ _ {0} \mid F _ {0}\right] .
$$

**Note (addendum).** Mathematical completion: Because $a _ {n}(F _ {0}) := ℙ[\text{Reject } ℍ _ {0} \mid F _ {0}] \in [0, 1]$ is a bounded real sequence for any sequence of measurable tests $\lbrace\psi _ {n}\rbrace _ {n \ge 1}$, $\limsup _ {n \to \infty} a _ {n}(F _ {0})$ always exists in $[0, 1]$ even when $\lim _ {n \to \infty} a _ {n}(F _ {0})$ fails to exist (compare `hansen_2022_econometrics :: Definition (9.3 asymptotic size)`). Note the symbol overload in this display: `Definition 13.8` uses $\alpha$ for the target significance level, whereas here $\alpha$ denotes the test's limiting Type I error at a fixed $F _ {0}$ (for a composite null $ℱ _ {0}$, pointwise asymptotic size over $ℱ _ {0}$ is $\sup _ {F _ {0} \in ℱ _ {0}} \limsup _ {n \to \infty} a _ {n}(F _ {0})$, which is strictly weaker in general than the uniform asymptotic size $\limsup _ {n \to \infty} \sup _ {F _ {0} \in ℱ _ {0}} a _ {n}(F _ {0})$ in `Definition (13.17 uniform asymptotic size)`).

**Note.** Section 13.9 Asymptotic t-test. Source passage: Ch_13/Ch_13.md, lines 361-365; manuscript p. 284.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
