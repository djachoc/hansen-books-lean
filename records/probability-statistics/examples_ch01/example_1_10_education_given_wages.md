[Probability and Statistics: records](../README.md) / [`examples_ch01`](README.md)

### Example (1.10 education given wages)

**Depends on:** Theorem 1.6, Example (1.7 wages given education), Example (1.6 joint wages and education)

**Statement.**
To revisit our real-world example of education and wages, recall that we calculated that the probability of a high wage (H) given a college degree (C) is $ℙ[H \mid C]=0.53$. Applying Bayes Rule we can find the probability that an individual has a college degree given that they have a high wage is

$$
    ℙ[C \mid H]=\frac{ℙ[H \mid C] ℙ[C]}{ℙ[H]}=\frac{0.53 \times 0.36}{0.31}=0.62 .
$$

The probability of a college degree given that they have a low wage (L) is

$$
    ℙ[C \mid L]=\frac{ℙ[L \mid C] ℙ[C]}{ℙ[L]}=\frac{0.47 \times 0.36}{0.69}=0.25 .
$$

Thus given this one piece of information (if the wage is above or below &#8203;\$25) we have probabilistic information about whether the individual has a college degree.

**Note (addendum).** Mathematical completion: In the second display, $ℙ[L \mid C] = 0.47$ is obtained from $L = H^{c}$ via $ℙ[H^{c} \mid C] = 1 - ℙ[H \mid C] \approx 1 - 0.53 = 0.47$. Using the unrounded joint probabilities from `Example (1.6 joint wages and education)` ($ℙ[H \cap C] = 0.19$ and $ℙ[L \cap C] = 0.17$; cf. companion `hansen_2022_econometrics :: Example (2.5 education and wages)`) gives $ℙ[C \mid H] = 0.19/0.31 = 19/31 \approx 0.6129$ (which rounds to ${0.61}$, whereas substituting the pre-rounded ${0.53}$ yields $0.53 \times 0.36/0.31 = 0.1908/0.31 \approx 0.6155 \to 0.62$) and $ℙ[C \mid L] = 0.17/0.69 = 17/69 \approx 0.2464 \to 0.25$.

**Note.** Section 1.10 Bayes Rule. Source passage: Ch_01/Ch_01.md, lines 387-399; manuscript p. 11.

**Note (references).** (1) Hansen, Bruce E. (2022): *Econometrics*, Princeton University Press. · [ISBN 978-0-691-23589-9](https://press.princeton.edu/books/hardcover/9780691235899/econometrics)
