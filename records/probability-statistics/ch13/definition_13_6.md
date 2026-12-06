[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition 13.6

**Depends on:** Definition (13.4 Type I and Type II errors), Definition 13.5, Definition (13.2 null distribution)

**Statement.**
**Definition 13.6** The **size** of a hypothesis test is the probability of a Type I error

$$
    ℙ\left[\text { Reject } ℍ _ {0} \mid F _ {0}\right]=\pi\left(F _ {0}\right) . \qquad (13.1)
$$

**Note (addendum).** Mathematical completion: Writing size as $\pi(F _ {0})$ yields a single scalar when the null hypothesis is simple ($ℱ _ {0} = \lbrace F _ {0}\rbrace$, `Definition 13.3`) or when the test is **similar** on $ℱ _ {0}$ ($\pi(F _ {0})$ is constant across all $F _ {0} \in ℱ _ {0}$, as for the pivotal Student $t$-test in `Theorem 13.2`). When $ℍ _ {0}$ is composite ($ℱ _ {0}$ contains multiple distributions and $\pi(F _ {0})$ varies with nuisance features of $F _ {0}$), $\pi(F _ {0})$ is the Type I error probability at a specific $F _ {0} \in ℱ _ {0}$, whereas the overall **size** of the test is the supremum $\sup _ {F _ {0} \in ℱ _ {0}} \pi(F _ {0})$ (termed **uniform size** in `Definition 13.10`; compare `hansen_2022_econometrics :: Definition (9.3 Type I error and size)`).

**Note.** Section 13.4 Type I and II Error. Source passage: Ch_13/Ch_13.md, lines 129-133; manuscript p. 277.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
