[Econometrics: records](../README.md) / [`ch02`](README.md)

### Definition (2.15 augmented regressor vector)

**Depends on:** Definition (2.5 conditional expectation function)

**Statement.**
An important special case is when the CEF $m(x)=𝔼[Y \mid X=x]$ is linear in $x$. In this case we can write the mean equation as

$$
    m(x)=x _ {1} \beta _ {1}+x _ {2} \beta _ {2}+\cdots+x _ {k} \beta _ {k}+\beta _ {k+1} .
$$

Notationally it is convenient to write this as a simple function of the vector $x$. An easy way to do so is to augment the regressor vector $X$ by listing the number "1" as an element. We call this the "constant" and the corresponding coefficient is called the "intercept". Equivalently, specify that the final element ${ }^{9}$ of the vector $x$ is $x _ {k}=1$. Thus (2.4) has been redefined as the $k \times 1$ vector

$$
    X=\left(\begin{array}{c}
    X _ {1} \cr
    X _ {2} \cr
    \vdots \cr
    X _ {k-1} \cr
    1
    \end{array}\right) . \qquad (2.12)
$$

**Referenced equations:**

$$
    X=\left(\begin{array}{c}
    X _ {1} \cr
    X _ {2} \cr
    \vdots \cr
    X _ {k}
    \end{array}\right) . \qquad (2.4)
$$

**Note.** Footnote 9 says that the constant may occupy any position. Section 2.15 Linear CEF. Source passage: Ch_02/Ch_02.md, lines 708-724; manuscript p. 30.
