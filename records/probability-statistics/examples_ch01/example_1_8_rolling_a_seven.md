[Probability and Statistics: records](../README.md) / [`examples_ch01`](README.md)

### Example (1.8 rolling a seven)

**Depends on:** Definition 1.2, Definition 1.4, Theorem 1.3

**Statement.**
As a bit more complicated example, what is the probability of "rolling a seven" from a pair of die, meaning that the two faces add to seven? We can calculate this as follows. Let $(x, y)$ denote the outcomes from the two (ordered) die. The following outcomes yield a seven: \{(1,6),(2,5),(3,4),(4,3),(5,2),(6,1)\}. The outcomes are disjoint. Thus by the third Axiom the probability of a seven is the sum

$$
    ℙ[7]=ℙ[1,6]+ℙ[2,5]+ℙ[3,4]+ℙ[4,3]+ℙ[5,2]+ℙ[6,1] .
$$

Assume the two die are independent of one another so the probabilities are products. For fair die the above expression equals

$$
    \begin{aligned}
    & ℙ[1] \times ℙ[6]+ℙ[2] \times ℙ[5]+ℙ[3] \times ℙ[4]+ℙ[4] \times ℙ[3]+ℙ[5] \times ℙ[2]+ℙ[6] \times ℙ[1] \cr
    & =\frac{1}{6} \times \frac{1}{6}+\frac{1}{6} \times \frac{1}{6}+\frac{1}{6} \times \frac{1}{6}+\frac{1}{6} \times \frac{1}{6}+\frac{1}{6} \times \frac{1}{6}+\frac{1}{6} \times \frac{1}{6} \cr
    & =6 \times \frac{1}{6^{2}} \cr
    & =\frac{1}{6} .
    \end{aligned}
$$

Now suppose that the dice are not fair. Suppose they are independent, but each is weighted so that the probability of a "1" is 2/6 and the probability of a "6" is 0 . We revise the calculation to find

$$
    \begin{aligned}
    & ℙ[1] \times ℙ[6]+ℙ[2] \times ℙ[5]+ℙ[3] \times ℙ[4]+ℙ[4] \times ℙ[3]+ℙ[5] \times ℙ[2]+ℙ[6] \times ℙ[1] \cr
    & =\frac{2}{6} \times \frac{0}{6}+\frac{1}{6} \times \frac{1}{6}+\frac{1}{6} \times \frac{1}{6}+\frac{1}{6} \times \frac{1}{6}+\frac{1}{6} \times \frac{1}{6}+\frac{0}{6} \times \frac{2}{6} \cr
    & =\frac{1}{9} .
    \end{aligned}
$$

**Note (addendum).** Mathematical completion: In the weighted-dice calculation, specifying $ℙ[\lbrace1\rbrace] = 2/6$ and $ℙ[\lbrace6\rbrace] = 0$ implicitly assumes the remaining four faces ${2}, 3, 4, 5$ retain probability ${1}/6$ each (so $\sum _ {k=1}^{6} ℙ[\lbrace k\rbrace] = 2/6 + 4(1/6) + 0 = 1$ satisfies Definition 1.2), since $ℙ[\lbrace1\rbrace] = 2/6$ and $ℙ[\lbrace6\rbrace] = 0$ alone determine only $\sum _ {k=2}^{5} ℙ[\lbrace k\rbrace] = 4/6$.

**Note.** Section 1.8 Independence. Source passage: Ch_01/Ch_01.md, lines 282-307; manuscript p. 9.
