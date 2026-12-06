[Probability and Statistics: records](../README.md) / [`ch03`](README.md)

### Definition (3.3 Rademacher distribution)

**Depends on:** none

**Statement.**
A **Rademacher** random variable is a two-point distribution. It is parameterized as

$$
    \begin{aligned}
    ℙ[X=-1] & =1 / 2 \cr
    ℙ[X=1] & =1 / 2 .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Setting $\pi(x) = \frac{1}{2}\mathbb{1}\lbrace x \in \lbrace-1, 1\rbrace\rbrace$ (${0}$ for $x \in ℝ \setminus \lbrace-1, 1\rbrace$), we have $\pi(-1) + \pi(1) = \frac{1}{2} + \frac{1}{2} = 1$, exact symmetry $X \stackrel{d}{=} -X$ (`Definition (2.20 symmetric distribution)`), and the affine representation $X \stackrel{d}{=} 2B - 1$ for $B \sim \mathop{\mathrm{Bernoulli}}\nolimits(1/2)$ (`Definition (3.2 Bernoulli distribution)`). Independent Rademacher multipliers drive empirical-process symmetrization and Khinchine's inequality in Boucheron, Lugosi, and Massart (2013, Theorem 15.9) and companion `hansen_2022_econometrics :: Definition (B.4 Rademacher random variable)`, `hansen_2022_econometrics :: Result (Symmetrization Inequality B.44)`, and `hansen_2022_econometrics :: Result (Khintchine's Inequality B.45)`.

**Note.** Section 3.3 Rademacher Distribution. Source passage: Ch_03/Ch_03.md, lines 47-54; manuscript p. 57.

**Note (references).** (1) Boucheron, S., Lugosi, G. and Massart, P. (2013). "Concentration Inequalities: A Nonasymptotic Theory of Independence." Oxford University Press. · [DOI 10.1093/acprof:oso/9780199535255.001.0001](https://doi.org/10.1093/acprof:oso/9780199535255.001.0001) (2) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
