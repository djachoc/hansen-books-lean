[Econometrics: records](../README.md) / [`examples_ch07`](README.md)

### Example (7.13 return to experience interval)

**Depends on:** Example (7.11 log wage transformations), Definition (7.13 conventional asymptotic confidence interval)

**Statement.**
Percentage return to experience (per year) for individuals with 10 years experience. A 90\% asymptotic confidence interval is $1.1 \pm 1.645 \times 0.4=[0.5,1.8]$. The interval is positive but broad. This indicates that the return to experience is positive, but of uncertain magnitude.

**Note (printed slip).** The interval is printed as 1.1 ± 1.645 × 0.4 = [0.5, 1.8]. Section 7.11 reports the point estimate as 1.16, and the endpoints [0.5, 1.8] are those of 1.16 ± 1.645 × 0.4; with 1.1 the lower endpoint would be 0.4. The standard error 0.4 used here is the correct one: it is the square root of the quadratic form displayed in Section 7.11, whose result is misprinted there as 0.55 and quoted as 0.6.

**Note (addendum).** Mathematical completion: At nominal level $1 - \alpha = 0.90$ ($\alpha = 0.10$), `Theorem 7.12` uses $c = \Phi^{-1}(0.95) \approx 1.64485$; combining the Section 7.11 point estimate $\widehat{\theta} _ {2} = 1.16$ with the exact HC2 standard error $s(\widehat{\theta} _ {2}) = \sqrt{0.1568} \approx 0.3960$ from (7.32) gives $1.16 \pm 1.64485 \times 0.3960 = [0.509, 1.811]$, matching the reported rounded interval $[0.5, 1.8]$.

**Note.** The interval uses 0.4, consistent with the HC2 quadratic form in Section 7.11, whose displayed result is 0.55. Section 7.13 Confidence Intervals. Source passage: Ch_07/Ch_07.md, lines 988-988; manuscript p. 181.
