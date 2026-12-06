[Probability and Statistics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.2

**Depends on:** Definition A.2

**Regime.** deterministic; real sequence a_n satisfying the Cauchy tail condition

**Delivers.** convergence of the sequence a_n to a finite limit

**Statement.**
**Theorem A.2** **Cauchy Criterion**. The sequence $a _ {n}$ converges if for all ${\epsilon\gt0}$

$$
    \inf _ {m} \sup _ {j\gt m}\left\vert a _ {j}-a _ {m}\right\vert \leq \epsilon .
$$

**Proof.** Not proved in source.

**Note (addendum).** Mathematical completion (omitted proof of Theorem A.2): Holds for sequences $(a _ {n}) _ {n \ge 1}$ in $ℝ$ (or any complete metric space such as $ℝ^{k}$ or $ℂ$ via `CompleteSpace.complete` / `cauchySeq_tendsto_of_complete` in `Mathlib`; Rudin (1976, Theorem 3.11) and Davidson (1994, Section 2.2), whereas completeness fails in $ℚ$), and the condition is both necessary and sufficient for convergence (`Definition A.2`). *Proof*: First verify equivalence with the standard two-index Cauchy condition: given ${\epsilon \gt 0}$, applying the displayed hypothesis with $\epsilon/3 \gt 0$ gives $\inf _ {m \ge 1} \sup _ {j \gt m} \vert a _ {j} - a _ {m}\vert \le \epsilon/3 \lt \epsilon/2$, so by definition of the infimum there exists $m _ {0} \ge 1$ with $\sup _ {j \gt m _ {0}} \vert a _ {j} - a _ {m _ {0}}\vert \lt \epsilon/2$; setting $N _ {\epsilon} := m _ {0} + 1$, the triangle inequality gives $\vert a _ {j} - a _ {k}\vert \le \vert a _ {j} - a _ {m _ {0}}\vert + \vert a _ {k} - a _ {m _ {0}}\vert \lt \epsilon$ for all $j, k \ge N _ {\epsilon}$. Taking $\epsilon = 1$ bounds $\vert a _ {n}\vert \le \max _ {1 \le i \le N _ {1}} \vert a _ {i}\vert + 1 \lt \infty$ for all $n \ge 1$, so $L _ {-} := \liminf _ {n \to \infty} a _ {n}$ (`Definition A.3`) and $L _ {+} := \limsup _ {n \to \infty} a _ {n}$ (`Definition A.4`) are finite real numbers with $L _ {-} \le L _ {+}$. For any ${\epsilon \gt 0}$ and all $j, k \ge N _ {\epsilon}$, $a _ {j} \le a _ {k} + \epsilon$; taking $\sup _ {j \ge N _ {\epsilon}}$ and then $\inf _ {k \ge N _ {\epsilon}}$ yields $L _ {+} \le \sup _ {j \ge N _ {\epsilon}} a _ {j} \le \inf _ {k \ge N _ {\epsilon}} a _ {k} + \epsilon \le L _ {-} + \epsilon$. Letting ${\epsilon \downarrow 0}$ gives $L _ {+} \le L _ {-}$, so $L _ {-} = L _ {+} =: a \in ℝ$, and the converse of `Theorem A.1` yields $a _ {n} \to a$. (Necessity: if $a _ {n} \to a \in ℝ$, choosing $N$ with $\vert a _ {n} - a\vert \le \epsilon/2$ for $n \ge N$ gives $\inf _ {m \ge 1} \sup _ {j \gt m} \vert a _ {j} - a _ {m}\vert \le \sup _ {j \gt N} \vert a _ {j} - a _ {N}\vert \le \epsilon$.)

**Note.** Section A.1 Limits. Source passage: Appendix_A/Appendix_A.md, lines 17-21; manuscript p. 372.

**Note (references).** (1) Davidson, James (1994): *Stochastic Limit Theory: An Introduction for Econometricians*, Oxford University Press. · [DOI 10.1093/0198774036.001.0001](https://doi.org/10.1093/0198774036.001.0001) (2) Rudin, Walter (1976): *Principles of Mathematical Analysis*, Third Edition, McGraw-Hill. · [ISBN 0-07-054235-X](https://openlibrary.org/isbn/007054235X)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L37-L51). Also: [`theorem_A_2_inf_sup`](../../../lean/Hansen_PSE/AppA/LimitsAndSeries.lean#L53-L72)
