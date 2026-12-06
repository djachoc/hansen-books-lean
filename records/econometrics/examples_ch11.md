<!-- Source: Hansen, Bruce E. (2022). Econometrics. Princeton University Press, Princeton, NJ. ISBN 978-0-691-23589-9 — examples_ch11.md. Verify against the printed book before relying on any single statement for a publication-grade proof. -->

<!-- Scope of this file: 1 entries (1 Example); 0 carry the book's own printed type-and-number label, the rest are descriptive IDs.
     Transcribed from the author's manuscript PDF compiled 7 September 2021 (xxiv + 1019 pages), not from the published edition: theorem, equation and page numbers are the manuscript's.
     Statements, proofs and referenced equations are verbatim from the manuscript, and were checked against its PDF pages.
     Built as a teaching knowledge base. Exercises (exercises_*.md) are posed by the book without solutions and are marked UNVERIFIED; worked examples are in examples_*.md. -->

### Example (11.12 Kenyan first-grade test scores PCA)

**Depends on:** Definition 11.1, Theorem 11.8, Result (11.12 covariance matrix and variance shares of principal components), Definition (11.12 sample principal components)

**Statement.**
In Section 4.21 we described the Duflo, Dupas, and Kremer (2011) dataset which is a sample of Kenyan first grade test scores. Following the authors we focused on the variable *totalscore* which is each student's composite test score. If you examine the data file you will find other pieces of information about the students' performance, including each student's score on separate sections of the test, with the labels *wordscore* (word recognition), *sentscore* (sentence recognition), *letterscore* (letter recognition), *spellscore* (spelling), *additions_score* (addition), *substractions_score* (subtraction), *multiplications_score* (multiplication). The "total" score sums the scores from the individual sections. Perhaps there is more information in the section scores. How can we learn about this from the data?

To illustrate we use the Duflo, Dupas, and Kremer (2011) dataset. In Table 11.1 we display the seven eigenvalues of the sample correlation matrix for the seven test scores described above. The seven eigenvalues sum to seven because we have applied PCA to the correlation matrix. The first eigenvalue is 4.0, implying that the first principal component explains 57\% of the variance of the seven test scores. The second eigenvalue is 1.0, implying that the second principal component explains 15\% of the variance. Together the first two components explain 72\% of the variance of the seven test scores.

In Table 11.2 we display the weight vectors (eigenvectors) for the first two principal components. The weights for the first component are all positive and similar in magnitude. This means that the first principal component is similar to a simple average of the seven test scores. This is quite fascinating. This is consistent with our intuition that a simple average (e.g. the variable *totalscore*) captures most of the information contained in the seven test scores. The weights for the second component have a different pattern. The four literacy scores receive negative weight and the three math scores receive positive weight with similar magnitudes. This means that the second principal component is similar to the difference between a student's math and verbal test scores. Taken together, the information in the first two principal components is equivalent to "average verbal" and "average math" test scores. What this shows is that 57\% of the variation in the seven section test scores can be explained by a simple average (e.g. *totalscore*), and 72\% can be explained by averages for the verbal and math halves of the test.

Table 11.1: Eigenvalue Decomposition of Sample Correlation Matrix

| &nbsp; | Eigenvalue | Proportion |
| :--- | :--- | :--- |
| 1 | 4.02 | 0.57 |
| 2 | 1.04 | 0.15 |
| 3 | 0.57 | 0.08 |
| 4 | 0.52 | 0.08 |
| 5 | 0.37 | 0.05 |
| 6 | 0.29 | 0.04 |
| 7 | 0.19 | 0.03 |


Table 11.2: Principal Component Weight Vectors

| &nbsp; | First | Second |
| :--- | :--- | :--- |
| words | 0.41 | -0.32 |
| sentences | 0.32 | -0.49 |
| letters | 0.40 | -0.13 |
| spelling | 0.43 | -0.28 |
| addition | 0.38 | 0.41 |
| subtraction | 0.35 | 0.52 |
| multiplication | 0.33 | 0.36 |

**Note (addendum).** Mathematical completion: Verifying the numerical decompositions in Tables 11.1 and 11.2 directly: the seven correlation-matrix eigenvalues sum to $4.02 + 1.04 + 0.57 + 0.52 + 0.37 + 0.29 + 0.19 = 7.00 = \mathop{\mathrm{tr}}\nolimits(\widehat{\Sigma})$, with exact variance proportions $4.02/7 \approx 0.5743$ ($57{\char"25}$), $1.04/7 \approx 0.1486$ ($15{\char"25}$), cumulative two-factor share $(4.02 + 1.04)/7 = 5.06/7 \approx 0.7229$ ($72{\char"25}$), and remaining shares $0.57/7 \approx 0.0814$, $0.52/7 \approx 0.0743$, $0.37/7 \approx 0.0529$, $0.29/7 \approx 0.0414$, and $0.19/7 \approx 0.0271$. In Table 11.2 (reported to two decimals), $\Vert\widehat{h} _ {1}\Vert^{2} = 0.41^{2} + 0.32^{2} + 0.40^{2} + 0.43^{2} + 0.38^{2} + 0.35^{2} + 0.33^{2} = 0.9912 \approx 1$ (with equal-weight unit benchmark $7^{-1/2} \approx 0.3780$), $\Vert\widehat{h} _ {2}\Vert^{2} = (-0.32)^{2} + (-0.49)^{2} + (-0.13)^{2} + (-0.28)^{2} + 0.41^{2} + 0.52^{2} + 0.36^{2} = 1.0059 \approx 1$, and $\widehat{h} _ {1}^{\prime}\widehat{h} _ {2} = -0.1312 - 0.1568 - 0.0520 - 0.1204 + 0.1558 + 0.1820 + 0.1188 = -0.0038 \approx 0$ (orthonormal up to two-decimal rounding). Moreover, defining the orthonormal verbal and math sub-average vectors $v _ {\mathrm{verb}} := \frac{1}{2}(1,1,1,1,0,0,0)^{\prime}$ and $v _ {\mathrm{math}} := \frac{1}{\sqrt{3}}(0,0,0,0,1,1,1)^{\prime}$, the squared projections onto $\mathop{\mathrm{span}}\nolimits\lbrace v _ {\mathrm{verb}}, v _ {\mathrm{math}}\rbrace$ equal $(\widehat{h} _ {1}^{\prime}v _ {\mathrm{verb}})^{2} + (\widehat{h} _ {1}^{\prime}v _ {\mathrm{math}})^{2} = 0.78^{2} + (1.06/\sqrt{3})^{2} \approx 0.9829$ ($99.2{\char"25}$ of $\Vert\widehat{h} _ {1}\Vert^{2}$) and $(\widehat{h} _ {2}^{\prime}v _ {\mathrm{verb}})^{2} + (\widehat{h} _ {2}^{\prime}v _ {\mathrm{math}})^{2} = (-0.61)^{2} + (1.29/\sqrt{3})^{2} \approx 0.9269$ ($92.1{\char"25}$ of $\Vert\widehat{h} _ {2}\Vert^{2}$), quantifying the approximate subspace equivalence between $(\widehat{U} _ {1}, \widehat{U} _ {2})$ and the verbal/math sub-averages.

**Note.** Applies correlation-matrix PCA to seven Kenyan first-grade test section scores from Duflo, Dupas, and Kremer (2011). Section 11.12 Principal Component Analysis. Source passage: Ch_11/Ch_11.md, lines 778-778, 818-845; manuscript p. 320-322.

**Note (references).** (1) Duflo, Esther, Pascaline Dupas, and Michael Kremer (2011): “Peer effects, teacher incentives, and the impact of tracking: Evidence from a randomized evaluation in Kenya,” *American Economic Review*, 101, 1739-1774. · [DOI 10.1257/aer.101.5.1739](https://doi.org/10.1257/aer.101.5.1739)
