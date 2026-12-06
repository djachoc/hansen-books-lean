[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.5 multinomial trial)

**Depends on:** none

**Statement.**
The term **multinomial** has two uses in econometrics.

(1) A single **multinomial** random variable or **multinomial trial** is a $K$-point distribution with support $\left\lbrace x _ {1}, \ldots, x _ {K}\right\rbrace$. The probability mass function is

$$
    \begin{aligned}
    \pi\left(x _ {j} \mid p _ {1}, \ldots, p _ {K}\right) & =p _ {j} \cr
    \sum _ {j=1}^{K} p _ {j} & =1 .
    \end{aligned}
$$

This can be written as

$$
    \pi\left(x _ {j} \mid p _ {1}, \ldots, p _ {K}\right)=p _ {1}^{x _ {1}} p _ {2}^{x _ {2}} \cdots p _ {K}^{x _ {K}} .
$$

A multinomial can be used to model categorical outcomes (e.g. car, bicycle, bus, or walk), ordered numerical outcomes (a roll of a $K$-sided die), or numerical outcomes on any set of support points. This is the most common usage of the term “multinomial” in econometrics.

**Note (addendum).** The product form $p _ 1^{x _ 1}p _ 2^{x _ 2}\cdots p _ K^{x _ K}$ printed for $\pi(x _ j\mid p _ 1,\ldots,p _ K)$ does not equal $p _ j$ if its exponents are the support points $x _ 1,\ldots,x _ K$ defined just before it. It equals $p _ j$ when the exponents are read as category indicators: one for the realised category $j$ and zero for the others.

**Note (addendum).** Mathematical completion: Well-posedness requires an integer $K \ge 1$, distinct support points $x _ {1}, \dots, x _ {K}$ (if $x _ {j} = x _ {\ell}$ for $j \ne \ell$ with $p _ {j} \ne p _ {\ell}$, $\pi(x _ {j} \mid p _ {1}, \dots, p _ {K}) = p _ {j}$ is not well-defined as a function of the outcome), and nonnegativity $p _ {j} \ge 0$ for every $j \in \lbrace1, \dots, K\rbrace$ ($p _ {j} \gt 0$ so all $K$ points belong to the support), since $\sum _ {j=1}^{K} p _ {j} = 1$ alone permits negative weights. Writing $d _ {k} = \mathbb{1}\lbrace X = x _ {k}\rbrace \in \lbrace0, 1\rbrace$ ($\sum _ {k=1}^{K} d _ {k} = 1$), the indicator product representation $ℙ[X = x _ {j}] = \prod _ {k=1}^{K} p _ {k}^{d _ {k}}$ holds on the probability simplex $\lbrace(p _ {1}, \dots, p _ {K}) : p _ {k} \ge 0,\thinspace \sum _ {k=1}^{K} p _ {k} = 1\rbrace$ under $0^{0} = 1$, forming the single-observation likelihood in companion `hansen_2022_econometrics :: Definition (26.2 multinomial response and response probability)` and `hansen_2022_econometrics :: Definition (26.3 simple multinomial logit)`; note also that purely categorical outcomes must be numerically encoded ($x _ {j} \in ℝ$) before expectations or variances can be formed.

**Note.** Section 3.5 Multinomial Distribution. Source passage: Ch_03/Ch_03.md, lines 96-113; manuscript p. 58.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
