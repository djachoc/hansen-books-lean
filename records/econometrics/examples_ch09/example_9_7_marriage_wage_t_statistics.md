[Econometrics: records](../README.md) / [`examples_ch09`](README.md)

### Example (9.7 marriage wage t-statistics)

**Depends on:** Definition (9.2 absolute t-statistic), Definition (9.3 significance level and asymptotic critical value), Example (Section 4.19 Empirical Example)

**Statement.**
Continuing with the wage regression estimates reported in Table 4.1, consider another question: Does marriage status affect wages? To test the hypothesis that marriage status has no effect on wages, we examine the t-statistics for the coefficients on "Married Male" and "Married Female" in Table 4.1, which are ${0.211} / 0.010=22$ and ${0.016} / 0.010=1.7$, respectively. The first exceeds the asymptotic 5\% critical value of 1.96 so we reject the hypothesis for men. The second is smaller than 1.96 so we fail to reject the hypothesis for women. Taking a second look at the statistics we see that the statistic for men (22) is exceptionally high and that for women (1.7) is only slightly below the critical value. Suppose that the t-statistic for women were slightly increased to 2.0 . This is larger than the critical value so would lead to the decision "Reject $ℍ _ {0}$ " rather than "Accept $ℍ _ {0}$ ". Should we really be making a different decision if the t-statistic is 2.0 rather than 1.7? The difference in values is small, shouldn't the difference in the decision be also small? Thinking through these examples it seems unsatisfactory to simply report "Accept $ℍ _ {0}$ " or "Reject $ℍ _ {0}$ ". These two decisions do not summarize the evidence. Instead, the magnitude of the statistic $T$ suggests a "degree of evidence" against $ℍ _ {0}$. How can we take this into account?

**Note (printed slip).** At the printed precision the quotients are 0.211/0.010 = 21.1 and 0.016/0.010 = 1.6, not 22 and 1.7. The reported t-statistics evidently use unrounded estimates: the p-value 0.094 given later in the section for “Married Female” corresponds to a t-statistic of about 1.67.

**Note (printed slip).** The text cites Table 4.1 for the marriage coefficients; they are in Table 4.2 (Section 4.19).

**Note (addendum).** Mathematical completion: Mathematically, the binary decision map $t \mapsto \mathbb{1}\lbrace\vert t\vert \gt c\rbrace$ is discontinuous at $\vert t\vert = c = \Phi^{-1}(0.975) \approx 1.960$, whereas the asymptotic p-value $t \mapsto 2(1 - \Phi(\vert t\vert))$ is smooth ($C^{\infty}$ on $ℝ \setminus \lbrace0\rbrace$) and strictly decreasing in $\vert t\vert$; inverting $p = 0.094 = 2(1 - \Phi(\vert T\vert))$ from `Example (9.7 marriage wage p-values)` recovers the unrounded t-statistic $\vert T\vert = \Phi^{-1}(1 - 0.047) \approx 1.6747 \simeq 1.7$.

**Note.** Section 9.7 P-Values. Source passage: Ch_09/Ch_09.md, lines 178-178; manuscript p. 227.
