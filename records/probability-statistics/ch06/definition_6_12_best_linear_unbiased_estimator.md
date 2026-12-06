[Probability and Statistics: records](../README.md) / [`ch06`](README.md)

### Definition (6.12 best linear unbiased estimator)

**Depends on:** Definition 6.9, Definition (6.10 sampling variance)

**Statement.**
In this section we derive the best linear unbiased estimator (BLUE) of $\mu$. By "best" we mean "lowest variance". By "linear" we mean "a linear function of $X _ {i}$ ". This class of estimators is $\widetilde{\mu}=\sum _ {i=1}^{n} w _ {i} X _ {i}$ where the weights $w _ {i}$ are freely selected.

**Note (addendum).** Mathematical completion: Requires $n \ge 1$ and deterministic weights $w _ {1}, \dots, w _ {n} \in ℝ$ not depending on the sample or unknown parameters (companion `hansen_2022_econometrics :: Definition (4.8 linear estimator)`). If the linear class is broadened to affine estimators $\widetilde{\mu} = w _ {0} + \sum _ {i=1}^{n}w _ {i}X _ {i}$ with deterministic intercept $w _ {0} \in ℝ$, requiring unbiasedness $𝔼 _ {F}[\widetilde{\mu}] = w _ {0} + (\sum _ {i=1}^{n}w _ {i})\mu(F) = \mu(F)$ across any family $ℱ$ containing at least two distributions with distinct means $\mu _ {1} \ne \mu _ {2}$ forces $(\sum _ {i=1}^{n}w _ {i} - 1)(\mu _ {1} - \mu _ {2}) = 0$, hence $\sum _ {i=1}^{n}w _ {i} = 1$ and $w _ {0} = 0$, reducing back to homogeneous linear combinations.

**Note.** Section 6.12 Best Unbiased Estimator. Source passage: Ch_06/Ch_06.md, lines 415-415; manuscript p. 138.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
