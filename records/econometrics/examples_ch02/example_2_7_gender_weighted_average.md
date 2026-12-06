[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.7 gender weighted average)

**Depends on:** Theorem 2.1, Example (2.3 mean wages by gender)

**Statement.**
Going back to our investigation of average log wages for men and women, the simple law states that

$$
    \begin{aligned}
    & 𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man}] ℙ[\mathit{gender}=\mathit{man}] \cr
    & +𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{woman}] ℙ[\mathit{gender}=\mathit{woman}] \cr
    & =𝔼[\log (\mathit{wage})] .
    \end{aligned}
$$

Or numerically,

$$
    3.05 \times 0.57+2.81 \times 0.43=2.95 \text {. }
$$

**Note (addendum).** Mathematical completion: The identity relies on $\lbrace\mathit{gender} = \mathit{man}\rbrace$ and $\lbrace\mathit{gender} = \mathit{woman}\rbrace$ forming a measurable binary partition of the worker population (${0.57} + 0.43 = 1.00$), and the numerical display rounds $3.05 \times 0.57 + 2.81 \times 0.43 = 1.7385 + 1.2083 = 2.9468$ to two decimal places (${2.95}$).

**Note.** Section 2.7 Law of Iterated Expectations. Source passage: Ch_02/Ch_02.md, lines 324-338; manuscript p. 21.
