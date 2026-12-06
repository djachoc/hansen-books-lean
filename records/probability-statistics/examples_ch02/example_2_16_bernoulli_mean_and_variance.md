[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.16 Bernoulli mean and variance)

**Depends on:** Definition 2.14, Definition 2.15, Exercise 2.4

**Statement.**
**Example**: A Bernoulli random variable takes the value 1 with probability $p$ and 0 with probability ${1}-p$.

$$
    X=\left\lbrace\begin{array}{llc}
    1 & \text { with probability } & p \cr
    0 & \text { with probability } & 1-p .
    \end{array}\right.
$$

This has mean and variance

$$
    \begin{aligned}
    \mu & =p \cr
    \sigma^{2} & =p(1-p) .
    \end{aligned}
$$

See Exercise 2.4.

**Note (addendum).** Mathematical completion: Requires $p \in [0, 1]$ so that $X$ has a valid probability mass function (under which $\sigma^{2} = p(1 - p) \in [0, 1/4]$, vanishing iff $p \in \lbrace0, 1\rbrace$; see `Result (3.2 Bernoulli moments)`).

**Note.** The text refers to Exercise 2.4 for the calculation. The exercise is posed without a solution. Section 2.16 Mean and Variance. Source passage: Ch_02/Ch_02.md, lines 761-779; manuscript p. 41.
