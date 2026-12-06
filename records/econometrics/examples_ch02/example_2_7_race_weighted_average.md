[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.7 race weighted average)

**Depends on:** Theorem 2.2, Example (2.3 gender and race gaps)

**Statement.**
As an example

$$
    \begin{aligned}
    & 𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man},\mathit{race}=\mathit{white}] ℙ[\mathit{race}=\mathit{white} \mid \mathit{gender}=\mathit{man}] \cr
    & +𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man},\mathit{race}=\mathit{Black}] ℙ[\mathit{race}=\mathit{Black} \mid \mathit{gender}=\mathit{man}] \cr
    & +𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man},\mathit{race}=\mathit{other}] ℙ[\mathit{race}=\mathit{other} \mid \mathit{gender}=\mathit{man}] \cr
    & =𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man}]
    \end{aligned}
$$

or numerically

$$
    3.07 \times 0.84+2.86 \times 0.08+3.03 \times 0.08=3.05 \text {. }
$$

**Note.** Section 2.7 Law of Iterated Expectations. Source passage: Ch_02/Ch_02.md, lines 351-366; manuscript p. 21.
