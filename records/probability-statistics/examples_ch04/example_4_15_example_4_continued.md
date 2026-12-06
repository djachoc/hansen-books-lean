[Probability and Statistics: records](../README.md) / [`examples_ch04`](README.md)

### Example (4.15 Example 4 continued)

**Depends on:** Example (4.14 Example 4 continued), Theorem 4.13

**Statement.**
**Example 4**: (continued). The conditional expectation of wages given education is displayed in Figure 4.11(b). The marginal probabilities of education were displayed in Figure 2.2(b). By the law of iterated expectations the unconditional expectation of wages is the sum of the products of these two displays. This is

$$
    \begin{aligned}
    𝔼[\text { wage }] & =11.75 \times 0.027+12.20 \times 0.011+13.78 \times 0.011+13.78 \times 0.011+14.04 \times 0.026+17.61 \times 0.274 \cr
    & +20.17 \times 0.182+21.49 \times 0.111+30.12 \times 0.229+35.16 \times 0.092+51.76 \times 0.037 \cr
    & ={\char"24} 23.90 .
    \end{aligned}
$$

This equals the average wage.

**Note (printed slip).** The wage calculation prints the product 13.78 × 0.011 twice. Counting it once gives 23.89686, which rounds to the stated &#8203;\$23.90.

**Note (addendum).** Mathematical completion: Complementing the printed-slip note on the duplicated ${13.78 \times 0.011}$ product, verify that the ten distinct education-category shares sum to ${0.027} + 0.011 + 0.011 + 0.026 + 0.274 + 0.182 + 0.111 + 0.229 + 0.092 + 0.037 = 1.000$ (whereas including the duplicated fourth term gives weight sum ${1.011}$ and ${24.04844}$), so the exact ten-category weighted average under `Theorem 4.13` (`hansen_2022_econometrics :: Theorem 2.1`) is ${23.89686}$, rounding to ${23.90}$ dollars.

**Note.** Section 4.15 Law of Iterated Expectations. Source passage: Ch_04/Ch_04.md, lines 899-909; manuscript p. 97.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
