[Econometrics: records](../README.md) / [`examples_ch02`](README.md)

### Example (2.5 education and wages)

**Depends on:** Example (2.3 gender and race gaps)

**Statement.**
An important determinant of wages is education. In many empirical studies economists measure educational attainment by the number of years ${ }^{7}$ of schooling. We will write this variable as *education*.

The conditional expectation of $\log(\mathit{wage})$ given *gender*, *race*, and *education* is a single number for each category. For example

$$
    𝔼[\log (\mathit{wage}) \mid \mathit{gender}=\mathit{man},\mathit{race}=\mathit{white}, \mathit{education}=12]=2.84 .
$$

We display in Figure 2.3 the conditional expectation of $\log(\mathit{wage})$ as a function of *education*, separately for (white) men and women. The plot is quite revealing. We see that the conditional expectation is increasing in years of education, but at a different rate for schooling levels above and below nine years. Another striking feature of Figure 2.3 is that the gap between men and women is roughly constant for all education levels. As the variables are measured in logs this implies a constant average percentage gap between men and women regardless of educational attainment.

*[Figure 2.3: image not reproduced; see manuscript p. 18.]*
Figure 2.3: Expected Log Wage as a Function of Education

${ }^{7}$ Here, *education* is defined as years of schooling beyond kindergarten. A high school graduate has $\mathit{education}=12$, a college graduate has $\mathit{education}=16$, a Master's degree has $\mathit{education}=18$, and a professional degree (medical, law or PhD) has $\mathit{education}=20$.

**Note.** Section 2.5 Conditional Expectation Function. Source passage: Ch_02/Ch_02.md, lines 211-211, 222-231, 2168-2168; manuscript p. 17-18.
