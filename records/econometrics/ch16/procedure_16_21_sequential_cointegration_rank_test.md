[Econometrics: records](../README.md) / [`ch16`](README.md)

### Procedure (16.21 sequential cointegration rank test)

**Depends on:** Definition (16.18 VECM trend specifications), Definition (16.21 VECM rank likelihood ratio trace statistic), Theorem 16.22

**Statement.**
Table 16.6: VECM Cointegration Rank Critical Values: Trend Model 2
| $m-r$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| 0.01\% | 22.4 | 37.3 | 55.7 | 78.5 | 105 | 135 | 169 | 208 | 250 | 296 | 347 | 402 |
| 0.1\% | 17.6 | 31.5 | 48.8 | 70.1 | 95.7 | 125 | 158 | 196 | 237 | 282 | 332 | 385 |
| 1\% | 12.8 | 25.1 | 41.3 | 61.3 | 85.4 | 113 | 146 | 182 | 222 | 266 | 314 | 366 |
| 2\% | 11.3 | 23.1 | 38.7 | 58.4 | 81.9 | 110 | 141 | 177 | 216 | 260 | 308 | 359 |
| 3\% | 10.4 | 21.9 | 37.2 | 56.5 | 79.8 | 107 | 138 | 174 | 213 | 256 | 304 | 355 |
| 4\% | 9.71 | 21.0 | 36.1 | 55.2 | 78.3 | 105 | 136 | 171 | 210 | 254 | 301 | 352 |
| 5\% | 9.19 | 20.3 | 35.2 | 54.1 | 77.0 | 104 | 135 | 170 | 208 | 251 | 298 | 349 |
| 7\% | 8.42 | 19.2 | 33.8 | 52.5 | 75.0 | 102 | 132 | 167 | 205 | 248 | 295 | 345 |
| 10\% | 7.57 | 18.0 | 32.3 | 50.6 | 72.8 | 99.0 | 129 | 163 | 202 | 244 | 290 | 341 |
| 15\% | 6.60 | 16.6 | 30.4 | 48.3 | 70.1 | 95.9 | 126 | 159 | 197 | 239 | 285 | 335 |
| 20\% | 5.89 | 15.5 | 29.0 | 46.5 | 67.9 | 93.4 | 123 | 156 | 194 | 235 | 281 | 330 |
| 30\% | 4.86 | 13.9 | 26.8 | 43.7 | 64.6 | 89.5 | 119 | 151 | 188 | 229 | 274 | 323 |
| 50\% | 3.45 | 11.4 | 23.4 | 39.4 | 59.4 | 83.4 | 111 | 143 | 179 | 219 | 263 | 312 |
| 70\% | 2.39 | 9.39 | 20.4 | 35.5 | 54.6 | 77.6 | 105 | 136 | 171 | 210 | 253 | 300 |
| 90\% | 1.35 | 6.96 | 16.7 | 30.4 | 48.1 | 69.9 | 95.7 | 125 | 159 | 197 | 239 | 285 |

Source: Calculated by simulation from one million replications of samples of size $n=10,000$.

Table 16.7: VECM Cointegration Rank Critical Values: Trend Model 3
| $m-r$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| 0.01\% | 15.2 | 31.5 | 49.0 | 71.0 | 96.9 | 125 | 159 | 196 | 238 | 283 | 333 | 386 |
| 0.1\% | 10.8 | 25.9 | 42.8 | 63.3 | 87.7 | 116 | 148 | 185 | 225 | 269 | 318 | 370 |
| 1\% | 6.63 | 20.0 | 35.5 | 54.7 | 77.9 | 105 | 136 | 171 | 210 | 253 | 300 | 351 |
| 2\% | 5.42 | 18.1 | 33.2 | 51.9 | 74.5 | 101 | 132 | 166 | 205 | 247 | 294 | 345 |
| 3\% | 4.72 | 17.0 | 31.7 | 50.2 | 72.5 | 98.9 | 128 | 163 | 202 | 244 | 290 | 341 |
| 4\% | 4.23 | 16.2 | 30.7 | 48.9 | 71.0 | 97.1 | 127 | 161 | 199 | 241 | 288 | 338 |
| 5\% | 3.85 | 15.5 | 29.8 | 47.9 | 69.8 | 95.7 | 126 | 160 | 197 | 239 | 285 | 335 |
| 7\% | 3.29 | 14.5 | 28.5 | 46.3 | 67.9 | 93.6 | 123 | 157 | 194 | 236 | 282 | 331 |
| 10\% | 2.71 | 13.4 | 27.1 | 44.5 | 65.8 | 91.1 | 120 | 154 | 191 | 232 | 277 | 327 |
| 15\% | 2.08 | 12.2 | 25.3 | 42.3 | 63.2 | 88.1 | 117 | 150 | 187 | 227 | 272 | 321 |
| 20\% | 1.64 | 11.2 | 24.0 | 40.7 | 61.2 | 85.7 | 114 | 147 | 183 | 224 | 268 | 317 |
| 30\% | 1.07 | 9.75 | 22.0 | 38.0 | 58.0 | 82.0 | 110 | 142 | 178 | 218 | 262 | 310 |
| 50\% | 0.45 | 7.68 | 18.9 | 34.0 | 53.1 | 76.2 | 103 | 134 | 169 | 208 | 251 | 298 |
| 70\% | 0.15 | 5.96 | 16.2 | 30.4 | 48.5 | 70.7 | 96.8 | 127 | 161 | 199 | 241 | 287 |
| 90\% | 0.02 | 4.04 | 12.8 | 25.7 | 42.5 | 63.3 | 88.1 | 117 | 150 | 187 | 227 | 272 |

Source: Calculated by simulation from one million replications of samples of size $n=10,000$.

The asymptotic distribution is a function only of $m-r$ and the trend specification. Asymptotic critical values ${ }^{18}$ are displayed in Tables 16.6-16.8 for $m-r$ up to 12 for Trend Models 2, 3, and 4. These are upper-tailed tests, so the null hypothesis that the cointegrating rank is $r$ is rejected if the test statistic is larger than the appropriate critical value; otherwise the null hypothesis is nor rejected. For example, the hypothesis of no cointegration is the same as $r=0$. The appropriate critical value is then the column corresponding to the number of variables $m$. For example, for Trend Model 2 with $m=4$ variables the 5\% critical value is 54.1. If $\mathrm{LR}(r)\gt54.1$ the hypothesis of no coingration is rejected (implying that the series are cointegrated); otherwise the hypothesis of no cointegration is not rejected.

How are the test statistics $\mathop{\mathrm{LR}}\nolimits(r)$ used in practice? When the cointegrating rank is unknown the statistics can be used to determine $r$. The conventional procedure is a sequential test. Start with $ℍ(0)$ (the null hypothesis of no cointegration) and the associated statistic LR(0) which has $m$ degrees of freedom. If the test rejects (if LR(0) exceeds the row $m$ critical value) this is evidence that there is at least one cointegrating vector, or $r \geq 1$. Next, take $ℍ(1)$ (the null hypothesis of one cointegrating vector) and the associated statistic LR(1) which has $m-1$ degrees of freedom. If this test also rejects (if LR(1) exceeds the row $m-1$ critical value) this is evidence that there is at least two cointegrating vectors, or $r \geq 2$. Continue this sequence of tests until one fails to reject.

For example, when there are two variables $(m=2)$ compare the statistic LR(0) against the $m=2$ critical value. If the test rejects (if the statistic exceeds the critical value) this is evidence that the series are cointegrated. If the test fails to reject the inference is uncertain.

Table 16.8: VECM Cointegration Rank Critical Values: Trend Model 4
| $m-r$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| 0.01\% | 27.4 | 44.4 | 64.6 | 90.0 | 117 | 150 | 186 | 226 | 271 | 319 | 372 | 428 |
| 0.1\% | 22.1 | 38.1 | 57.4 | 81.0 | 108 | 139 | 175 | 214 | 258 | 305 | 356 | 412 |
| 1\% | 16.6 | 31.2 | 49.4 | 71.5 | 97.6 | 128 | 162 | 200 | 242 | 288 | 338 | 392 |
| 2\% | 14.9 | 29.0 | 46.7 | 68.4 | 94.0 | 124 | 157 | 195 | 236 | 282 | 332 | 385 |
| 3\% | 13.9 | 27.6 | 45.1 | 66.4 | 91.8 | 121 | 154 | 192 | 233 | 278 | 328 | 381 |
| 4\% | 13.1 | 26.7 | 43.9 | 65.0 | 90.1 | 119 | 152 | 189 | 230 | 275 | 325 | 378 |
| 5\% | 12.5 | 25.9 | 42.9 | 63.9 | 88.8 | 118 | 151 | 187 | 228 | 273 | 322 | 375 |
| 7\% | 11.7 | 24.7 | 41.4 | 62.1 | 86.7 | 115 | 148 | 184 | 225 | 270 | 318 | 371 |
| 10\% | 10.7 | 23.3 | 39.8 | 60.1 | 84.4 | 113 | 145 | 181 | 221 | 266 | 314 | 366 |
| 15\% | 9.53 | 21.7 | 37.7 | 57.6 | 81.5 | 109 | 141 | 177 | 217 | 261 | 309 | 360 |
| 20\% | 8.70 | 20.5 | 36.2 | 55.7 | 79.2 | 107 | 138 | 174 | 213 | 257 | 304 | 356 |
| 30\% | 7.45 | 18.7 | 33.8 | 52.8 | 75.7 | 103 | 134 | 169 | 207 | 250 | 297 | 348 |
| 50\% | 5.70 | 15.9 | 30.0 | 48.1 | 70.2 | 96.2 | 126 | 160 | 198 | 240 | 286 | 336 |
| 70\% | 4.28 | 13.5 | 26.7 | 43.8 | 65.0 | 90.1 | 119 | 152 | 189 | 231 | 276 | 325 |
| 90\% | 2.79 | 10.5 | 22.4 | 38.2 | 58.0 | 81.8 | 110 | 141 | 177 | 217 | 261 | 309 |

Source: Calculated by simulation from one million replications of samples of size $n=10,000$.

This testing procedure is appealing when $m$ is small (e.g. $m \leq 4$ ) but is less appealing for large $m$. With large $m$ the procedure has several challenges. Sequential testing requires multiple testing for which it is difficult to control Type I error. Simultaneously the test can have low power implying that the procedure is likely to "identify" an inappropriately low value of $r$.

An alternative approach is to use cointegration tests to verify a selected specification. Start with economic modeling to motivate the cointegrating rank $r$. The likelihood ratio $\mathrm{LR}(r)$ can be used to test this assumption against the unrestricted VAR. If the test rejects $ℍ(r)$ this is evidence that the proposed model is incorrect.

In Stata use `vecrank` to calculate the LR tests for cointegrating rank. The output is a table displaying LR(r) for $r=0, \ldots, m-1$ along with the asymptotic 5\% critical values. The p-value can be calculated from Tables 16.6-16.8.

**Note (printed slip).** The sequential testing paragraph twice refers to 'the row $m$ critical value' and 'the row $m - 1$ critical value'; in Tables 16.6-16.8, $m - r$ indexes columns rather than rows, so read 'column $m$' and 'column $m - 1$'.

**Note (addendum).** Mathematical completion: Despite involving up to $m$ sequential tests $\mathop{\mathrm{LR}}\nolimits(0), \mathop{\mathrm{LR}}\nolimits(1), \dots, \mathop{\mathrm{LR}}\nolimits(m - 1)$ at fixed nominal level $\alpha \in (0, 1)$, Johansen's bottom-up estimator $\widehat{r} := \min\lbrace r \in \lbrace0, \dots, m - 1\rbrace : \mathop{\mathrm{LR}}\nolimits(r) \le c _ {m-r, 1-\alpha}\rbrace$ ($\widehat{r} := m$ if all $m$ tests reject) suffers **no asymptotic multiple-testing size inflation** under the true cointegrating rank $r _ {0} \in \lbrace0, \dots, m\rbrace$ (Johansen (1995, Theorem 12.1); Lütkepohl (2005, Section 8.2.1)): (1) If $r _ {0} = 0$, $\lbrace\widehat{r} \gt 0\rbrace = \lbrace\mathop{\mathrm{LR}}\nolimits(0) \gt c _ {m, 1-\alpha}\rbrace$, so $\lim _ {n \to \infty}ℙ(\widehat{r} = 0) = 1 - \alpha$ and $\lim _ {n \to \infty}ℙ(\widehat{r} \gt 0) = \alpha$ directly by `Theorem 16.22`. (2) If $1 \le r _ {0} \le m$, then for every $j \lt r _ {0}$ the $(j + 1)$-th largest canonical correlation converges in probability to a *strictly positive* population canonical correlation $\lambda _ {j+1} \in (0, 1)$ (as shown in `Theorem 16.22`), so $\mathop{\mathrm{LR}}\nolimits(j) = -n\sum _ {i=j+1}^{m}\log(1 - \widehat{\lambda} _ {i}) \ge -n\log(1 - \widehat{\lambda} _ {r _ {0}}) = n\bigl(-\log(1 - \lambda _ {r _ {0}}) + o _ {p}(1)\bigr) \xrightarrow{p} +\infty$ at rate $O _ {p}(n)$! Consequently $\lim _ {n \to \infty}ℙ(\widehat{r} \lt r _ {0}) \le \sum _ {j=0}^{r _ {0}-1}\lim _ {n \to \infty}ℙ(\mathop{\mathrm{LR}}\nolimits(j) \le c _ {m-j, 1-\alpha}) = 0$ (zero asymptotic probability of under-selecting $r _ {0}$!). For $r _ {0} \lt m$, the event $\lbrace\widehat{r} = r _ {0}\rbrace = \bigcap _ {j=0}^{r _ {0}-1}\lbrace\mathop{\mathrm{LR}}\nolimits(j) \gt c _ {m-j, 1-\alpha}\rbrace \cap \lbrace\mathop{\mathrm{LR}}\nolimits(r _ {0}) \le c _ {m-r _ {0}, 1-\alpha}\rbrace$ therefore differs from $\lbrace\mathop{\mathrm{LR}}\nolimits(r _ {0}) \le c _ {m-r _ {0}, 1-\alpha}\rbrace$ by an event of probability $o(1)$, proving $\lim _ {n \to \infty}ℙ(\widehat{r} = r _ {0}) = 1 - \alpha$ and $\lim _ {n \to \infty}ℙ(\widehat{r} \gt r _ {0}) = \alpha$ (while if $r _ {0} = m$, $\lim _ {n \to \infty}ℙ(\widehat{r} = m) = 1$; choosing $\alpha _ {n} \to 0$ with $-n^{-1}\log\alpha _ {n} \to 0$ makes $\widehat{r} \xrightarrow{p} r _ {0}$ fully consistent!). The practical distortion noted in the text for large $m$ is *finite-sample* size distortion (requiring Bartlett or bootstrap corrections when $m p/n$ is non-negligible) and low finite-sample power when $\lambda _ {r _ {0}}$ is close to ${0}$. Also note that if Trend Model 3 is used when $\alpha _ {\perp}^{\prime}a = 0$ may hold, Pantula's (1989) joint $(r, \text{trend})$ intersection principle avoids under-sizing/over-rejecting at $m - r = 1$ (Johansen (1995, Section 12.2)).

**Note.** Provides asymptotic critical values for Johansen's trace test under Trend Models 2, 3, and 4 (Tables 16.6-16.8), the sequential bottom-up rank selection procedure ($r = 0, 1, \dots$ until first non-rejection), the theory-guided specification test alternative, and the Stata `vecrank` command. Section 16.21 Testing for Cointegration in a VECM. Source passage: Ch_16/Ch_16.md, lines 1255-1274, 1295-1314, 1318-1347, 1364-1364; manuscript p. 588-591.

**Note (references).** (1) Johansen, Soren (1995): *Likelihood-Based Inference in Cointegrated Vector Auto-Regressive Models*, Oxford University Press. · [DOI 10.1093/0198774508.001.0001](https://doi.org/10.1093/0198774508.001.0001) (2) Lütkepohl, Helmut (2005): *New Introduction to Multiple Time Series Analysis*, Springer. · [DOI 10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1) (3) Pantula, Sastry G. (1989): “Testing for unit roots in time series data,” *Econometric Theory*, 5, 256-271. · [DOI 10.1017/s0266466600012421](https://doi.org/10.1017/s0266466600012421)
