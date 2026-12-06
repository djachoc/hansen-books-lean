[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.26 identification of the mean)

**Depends on:** Definition 4.23

**Statement.**
Take, for example, the mean $\mu=𝔼[Y]$. It is uniquely determined if $𝔼\vert Y\vert\lt\infty$, so it is clear that $\mu$ is identified for the set $ℱ=\left\lbrace F: \int _ {-\infty}^{\infty}\vert y\vert d F(y)\lt\infty\right\rbrace$. However, $\mu$ is also defined when it is either positive or negative infinity. Hence, defining $I _ {1}$ and $I _ {2}$ as in (2.8) and (2.9), we can deduce that $\mu$ is identified on the set $ℱ=\left\lbrace F:\left\lbrace I _ {1}\lt\infty\right\rbrace \cup\left\lbrace I _ {2}\gt-\infty\right\rbrace\right\rbrace$.

**Referenced equations:**

$$
    \begin{aligned}
    & I _ {1}=\int _ {0}^{\infty} x d F(x)  \qquad (2.8)
    \end{aligned}
$$

$$
    \begin{aligned}
    & I _ {2}=\int _ {-\infty}^{0} x d F(x). \qquad (2.9)
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: Here $Y$ is fully observed ($M(F) = F$) and the parameter space is extended from $ℝ$ (`Definition 4.23`) to $\overline{ℝ} = [-\infty, +\infty]$ (`Definition 2.23`; cf. `hansen_2022_econometrics :: Definition 2.10`): since $I _ {1} = \int _ {0}^{\infty} y\thinspace dF(y) \in [0, +\infty]$ and $I _ {2} = \int _ {-\infty}^{0} y\thinspace dF(y) \in [-\infty, 0]$ (uniquely determined by $F$ via Dynkin's $\pi\text{-}\lambda$ theorem), $\lbrace I _ {1} \lt \infty\rbrace \cup \lbrace I _ {2} \gt -\infty\rbrace$ is the exact domain on which $\mu = I _ {1} + I _ {2} \in [-\infty, +\infty]$ avoids the indeterminate form $+\infty - \infty$, whereas finite real-valued identification ($\mu \in ℝ$) holds on $\lbrace F : I _ {1} \lt \infty \text{ and } I _ {2} \gt -\infty\rbrace = \lbrace F : \int _ {-\infty}^{\infty} \vert y\vert\thinspace dF(y) \lt \infty\rbrace$.

**Note.** The passage allows the mean to take extended-real values as well as finite values. Section 4.26 Identification. Source passage: Ch_04/Ch_04.md, lines 1549-1549; manuscript p. 108.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
