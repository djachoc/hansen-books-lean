[Probability and Statistics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.3 Poisson probability masses)

**Depends on:** Definition 2.4

**Statement.**
An example of a countably infinite discrete random variable is

$$
    ℙ[X=k]=\frac{e^{-1}}{k!}, \quad k=0,1,2, \ldots . \qquad (2.1)
$$

This is a valid probability function since $e=\sum _ {k=0}^{\infty} 1 / k!$. The support is $𝒳=\lbrace0,1,2, \ldots\rbrace$ with probability mass function $\pi _ {j}=e^{-1} /(j!)$ for $j \geq 0$. (This a special case of the Poisson distribution which will be defined in Section 3.6.)

It can be useful to plot a probability mass function as a bar graph to visualize the relative frequency of occurrence. Figure 2.2(a) displays the probability mass function for the distribution (2.1). The height of each bar is the the probability $\pi _ {j}$ at the support point. While the distribution is countably infinite the probabilities are negligible for $k \geq 6$ so we have plotted the probability mass function for $k \leq 5$. You can see that the probabilities for $k=0$ and $k=1$ are about 0.37, that for $k=2$ about 0.18, for $k=3$ is 0.06 and for $k=4$ the probability is 0.015.

**Note (addendum).** Mathematical completion: Unit normalization follows from the Maclaurin series $e^{1} = \sum _ {k=0}^{\infty}1/k!$ (Definition A.10), giving $\sum _ {k=0}^{\infty}\pi _ {k} = e^{-1}\sum _ {k=0}^{\infty}1/k! = 1$ with $\pi _ {k} \gt 0$ for every integer $k \ge 0$ (`Definition (3.6 Poisson distribution)` at $\lambda = 1$). Exact values for the plotted bars are $\pi _ {0} = \pi _ {1} = e^{-1} \approx 0.3679$, $\pi _ {2} = e^{-1}/2 \approx 0.1839$, $\pi _ {3} = e^{-1}/6 \approx 0.0613$, $\pi _ {4} = e^{-1}/24 \approx 0.0153$, $\pi _ {5} = e^{-1}/120 \approx 0.0031$, and omitted tail probability $ℙ[X \ge 6] = 1 - \sum _ {k=0}^{5}\pi _ {k} \approx 0.000594$.

**Note.** Section 2.3 Discrete Random Variables. Source passage: Ch_02/Ch_02.md, lines 51-59; manuscript p. 23-24.
