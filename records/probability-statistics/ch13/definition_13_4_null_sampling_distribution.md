[Probability and Statistics: records](../README.md) / [`ch13`](README.md)

### Definition (13.4 null sampling distribution)

**Depends on:** Definition (13.2 null distribution), Definition (13.3 test statistic and critical value)

**Statement.**
To calculate the size of a test observe that $T$ is a random variable so has a sampling distribution $G(x \mid F)=ℙ[T \leq x]$. In general this depends on the population distribution $F$. The sampling distribution evaluated at the null distribution $G _ {0}(x)=G\left(x \mid F _ {0}\right)$ is called the **null sampling distribution** – it is the distribution of the statistic $T$ when the null hypothesis is true.

**Note (addendum).** Mathematical completion: For each $F \in ℱ$, $G(x \mid F) := P _ {F}^{\otimes n}(\lbrace T \le x\rbrace)$ is a nondecreasing, right-continuous cumulative distribution function on $ℝ$ with $\lim _ {x \to -\infty} G(x \mid F) = 0$ and $\lim _ {x \to +\infty} G(x \mid F) = 1$ (provided $T$ is finite $P _ {F}^{\otimes n}$-almost surely). A single null sampling distribution $G _ {0}(x) = G(x \mid F _ {0})$ is uniquely determined by $ℍ _ {0}$ if and only if either $ℍ _ {0}$ is simple ($ℱ _ {0} = \lbrace F _ {0}\rbrace$) or $T$ is **pivotal** on $ℱ _ {0}$ (meaning $G(\cdot \mid F _ {0})$ does not depend on $F _ {0} \in ℱ _ {0}$, as in `Theorem 13.2`; compare the large-sample counterpart in `hansen_2022_econometrics :: Definition (9.3 asymptotically pivotal statistic)`).

**Note.** Section 13.4 Type I and II Error. Source passage: Ch_13/Ch_13.md, lines 145-145; manuscript p. 277.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
