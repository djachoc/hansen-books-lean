[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.17 three race categories)

**Depends on:** Definition (2.17 dummy variable), Definition (2.15 linear CEF model)

**Statement.**
We started this section by saying that the conditional expectation is linear whenever all regressors take only a finite number of possible values. How can we see this? Take a **categorical** variable, such as *race*. For example, we earlier divided *race* into three categories. We can record categorical variables using numbers to indicate each category, for example

$$
    X _ {3}=\left\lbrace\begin{array}{lll}
    1 & \text { if } & \mathit{white} \cr
    2 & \text { if } & \mathit{Black} \cr
    3 & \text { if } & \mathit{other.}
    \end{array}\right.
$$

When doing so, the values of $X _ {3}$ have no meaning in terms of magnitude, they simply indicate the relevant category.

When the regressor is categorical the conditional expectation of $Y$ given $X _ {3}$ takes a distinct value for each possibility:

$$
    𝔼\left[Y \mid X _ {3}\right]=\left\lbrace\begin{array}{lll}
    \mu _ {1} & \text { if } & X _ {3}=1 \cr
    \mu _ {2} & \text { if } & X _ {3}=2 \cr
    \mu _ {3} & \text { if } & X _ {3}=3 .
    \end{array}\right.
$$

This is not a linear function of $X _ {3}$ itself, but it can be made a linear function by constructing dummy variables for two of the three categories. For example

$$
    \begin{aligned}
    & X _ {4}=\left\lbrace\begin{array}{llc}
    1 & \text { if } & \mathit{Black} \cr
    0 & \text { if } & \mathit{not\nobreakspace Black}
    \end{array}\right. \cr
    & X _ {5}=\left\lbrace\begin{array}{llc}
    1 & \text { if } & \mathit{other} \cr
    0 & \text { if } & \mathit{not\nobreakspace other} .
    \end{array}\right.
    \end{aligned}
$$

In this case, the categorical variable $X _ {3}$ is equivalent to the pair of dummy variables $\left(X _ {4}, X _ {5}\right)$. The explicit relationship is

$$
    X _ {3}=\left\lbrace\begin{array}{lll}
    1 & \text { if } & X _ {4}=0 \text { and } X _ {5}=0 \cr
    2 & \text { if } & X _ {4}=1 \text { and } X _ {5}=0 \cr
    3 & \text { if } & X _ {4}=0 \text { and } X _ {5}=1 .
    \end{array}\right.
$$

Given these transformations, we can write the conditional expectation of $Y$ as a linear function of $X _ {4}$ and $X _ {5}$

$$
    𝔼\left[Y \mid X _ {3}\right]=𝔼\left[Y \mid X _ {4}, X _ {5}\right]=\beta _ {1} X _ {4}+\beta _ {2} X _ {5}+\beta _ {3} .
$$

We can write the CEF as either $𝔼\left[Y \mid X _ {3}\right]$ or $𝔼\left[Y \mid X _ {4}, X _ {5}\right]$ (they are equivalent), but it is only linear as a function of $X _ {4}$ and $X _ {5}$.

This setting is similar to the case of two dummy variables, with the difference that we have not included the interaction term $X _ {4} X _ {5}$. This is because the event $\left\lbrace X _ {4}=1\right.$ and $\left.X _ {5}=1\right\rbrace$ is empty by construction, so $X _ {4} X _ {5}=0$ by definition.

**Note (addendum).** Mathematical completion: Because $\Phi(x _ {3}) := (\mathbb{1}\lbrace x _ {3} = 2\rbrace, \mathbb{1}\lbrace x _ {3} = 3\rbrace)$ maps ${\lbrace1, 2, 3\rbrace}$ bijectively onto $\lbrace(0, 0), (1, 0), (0, 1)\rbrace$ with Borel inverse $x _ {3} = 1 + x _ {4} + 2x _ {5}$, the generated $\text{sub-}\sigma$-algebras coincide ($\sigma(X _ {3}) = \sigma(X _ {4}, X _ {5})$ by Davidson (1994, Theorem 10.4)), proving $𝔼[Y \mid X _ {3}] = 𝔼[Y \mid X _ {4}, X _ {5}]$ $ℙ$-almost surely whenever $𝔼\vert Y\vert \lt \infty$, with $\beta _ {3} = \mu _ {1}$, $\beta _ {1} = \mu _ {2} - \mu _ {1}$, and $\beta _ {2} = \mu _ {3} - \mu _ {1}$. Note also the *dummy-variable trap*: including a third category indicator $X _ {6} := \mathbb{1}\lbrace X _ {3} = 1\rbrace$ alongside $(X _ {4}, X _ {5}, 1)^{\prime}$ violates `Assumption 2.1` part 3 because $X _ {4} + X _ {5} + X _ {6} - 1 = 0$ identically, whereas $(X _ {4}, X _ {5}, 1)^{\prime}$ has positive definite design matrix if and only if $ℙ[X _ {3} = j] \gt 0$ for all $j \in \lbrace1, 2, 3\rbrace$.

**Note.** Section 2.17 Linear CEF with Dummy Variables. Source passage: Ch_02/Ch_02.md, lines 882-937; manuscript p. 33.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001)
