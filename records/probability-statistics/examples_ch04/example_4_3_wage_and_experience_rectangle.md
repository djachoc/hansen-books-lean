[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.3 wage and experience rectangle)

**Depends on:** Result (4.3 rectangle probability from the joint distribution)

**Statement.**
The shaded region is the set $\lbrace a\lt x \leq b, c\lt y \leq d\rbrace$. The probability that ( $X, Y$ ) is in the set is the joint probability that $X$ is in $(a, b]$ and $Y$ is in $(c, d]$, and can be calculated from the distribution function evaluated at the four corners. For example

$$
    \begin{aligned}
    ℙ[10\lt\text { wage } \leq 20,10\lt\text { experience } \leq 20] & =F(20,20)-F(20,10)-F(10,20)+F(10,10) \cr
    & =0.265-0.131-0.073+0.042 \cr
    & =0.103 .
    \end{aligned}
$$

Thus about 10\% of wage earners satisfy these conditions.

*[Figure 4.5: image not reproduced; see manuscript p. 78.]*
Figure 4.5: Probability and Distribution Functions

**Note (addendum).** Mathematical completion: Evaluating `Result (4.3 rectangle probability from the joint distribution)` at $(a, b) = (10, 20)$ and $(c, d) = (10, 20)$ gives ${0.265} - 0.131 - 0.073 + 0.042 = 0.103$ exactly; note that because survey work experience is reported in integer years with positive point masses, the half-open inclusions $10 \lt \mathit{wage} \le 20$ and $10 \lt \mathit{experience} \le 20$ exclude the boundary lines $\lbrace\mathit{wage} = 10\rbrace$ and $\lbrace\mathit{experience} = 10\rbrace$ while including ${20}$.

**Note.** Section 4.3 Bivariate Distribution Functions. Source passage: Ch_04/Ch_04.md, lines 58-71; manuscript p. 77-78.
