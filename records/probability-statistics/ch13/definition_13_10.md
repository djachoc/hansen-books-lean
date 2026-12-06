[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition 13.10

**Depends on:** Definition 13.6, Definition 13.4

**Statement.**
**Definition 13.10** The **uniform size** of a hypothesis test is

$$
    \alpha=\sup _ {F _ {0} \in ℱ _ {0}} ℙ\left[\text { Reject } ℍ _ {0} \mid F _ {0}\right] .
$$

**Note (addendum).** Mathematical completion: Requires $ℱ _ {0} \ne \emptyset$ so that $\sup _ {F _ {0} \in ℱ _ {0}} ℙ[\text{Reject } ℍ _ {0} \mid F _ {0}] \in [0, 1]$ (`hansen_2022_econometrics :: Definition (9.3 Type I error and size)`). A test $\psi$ has finite-sample level $\alpha _ {0} \in (0, 1)$ on $ℱ _ {0}$ if and only if its uniform size is at most $\alpha _ {0}$, and is called **similar** of size $\alpha _ {0}$ on $ℱ _ {0}$ if $ℙ[\text{Reject } ℍ _ {0} \mid F _ {0}] = \alpha _ {0}$ for every $F _ {0} \in ℱ _ {0}$ (as in `Theorem 13.2`, `Theorem 13.8`, and `Exercise 13.9`; Lehmann and Romano (2005, Section 4.3)).

**Note.** Here ℱ₀ is the class of distributions satisfying the null hypothesis. The preceding paragraph introduces this notation and the following paragraph says that many classical authors simply call this the size of the test. Section 13.17 Asymptotic Uniformity. Source passage: Ch_13/Ch_13.md, lines 726-730; manuscript p. 292.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics) (2) Lehmann, Erich L. and Joseph P. Romano (2005): *Testing Statistical Hypotheses*, Third Edition, Springer. · [DOI 10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X)
