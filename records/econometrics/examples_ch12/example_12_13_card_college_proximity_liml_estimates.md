[Econometrics: records](../README.md) / [`examples_ch12`](README.md)

### Example (12.13 Card college proximity LIML estimates)

**Depends on:** Example (Section 12.6 College Proximity), Definition (12.13 limited information maximum likelihood estimator)

**Statement.**
Returning to the Card college proximity example we now present the LIML estimates of the equation with the two instruments (public, private). They are reported in the final column of Table 12.1. They are quite similar to the 2SLS estimates.

The LIML estimator may be calculated in Stata using the `ivregress liml` command.

**Note (addendum).** Mathematical completion: Quantitatively, the close agreement between 2SLS(a) ($\widehat{\beta} _ {2\mathrm{sls},\mathit{edu}} = 0.161$, s.e. ${0.040}$) and LIML ($\widehat{\beta} _ {\mathrm{liml},\mathit{edu}} = 0.164$, s.e. ${0.042}$) in `Table 12.1` reflects both strong identification ($\mathrm{F} = 13.87$, single overidentifying restriction $\ell - k = 1$) and tiny eigenvalue excess $\widehat{\mu} = \widehat{\kappa} - 1$: from `Table 12.1`, the Anderson–Rubin / Sargan statistic is $n\widehat{\mu} \approx 0.82$ on $n = 3{,}010$ observations, so $\widehat{\kappa} \approx 1 + 0.82/3010 \approx 1.00027$, making the k-class shift $-\widehat{\mu}𝑴 _ {𝒁}$ in `Result (12.19 asymptotic equivalence of LIML and 2SLS)` negligible.

**Note.** Section 12.13 Limited Information Maximum Likelihood. Source passage: Ch_12/Ch_12.md, lines 905-907; manuscript p. 349.
