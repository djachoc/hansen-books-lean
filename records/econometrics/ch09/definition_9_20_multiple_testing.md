[Econometrics: records](../README.md) / [`ch09`](README.md)

### Definition (9.20 multiple testing)

**Depends on:** none

**Statement.**
In most applications economists examine a large number of estimates, test statistics, and p-values. What does it mean (or does it mean anything) if one statistic appears to be "significant" after examining a large number of statistics? This is known as the problem of **multiple testing** or **multiple comparisons**.

**Note (addendum).** Mathematical completion: Given a finite family of $k \ge 1$ null hypotheses $ℍ _ {1}, \dots, ℍ _ {k}$, each data distribution $P \in 𝒫$ determines an unknown subset of true nulls $I _ {0}(P) := \lbrace j \in \lbrace1, \dots, k\rbrace : P \text{ satisfies } ℍ _ {j}\rbrace \subseteq \lbrace1, \dots, k\rbrace$, and a multiple-testing procedure returns a random rejected index set $\widehat{ℛ} \subseteq \lbrace1, \dots, k\rbrace$; **weak FWER control** bounds $ℙ _ {P}[\widehat{ℛ} \neq \emptyset] \le \alpha$ only when $I _ {0}(P) = \lbrace1, \dots, k\rbrace$ (as a single joint Wald test does without identifying individual false nulls), whereas **strong FWER control** bounds the familywise error rate $\mathop{\mathrm{FWER}}\nolimits _ {P} := ℙ _ {P}[\widehat{ℛ} \cap I _ {0}(P) \neq \emptyset] \le \alpha$ across *every* configuration $I _ {0}(P) \subseteq \lbrace1, \dots, k\rbrace$.

**Note.** Section 9.20 Multiple Tests and Bonferroni Corrections. Source passage: Ch_09/Ch_09.md, lines 851-851; manuscript p. 244.
