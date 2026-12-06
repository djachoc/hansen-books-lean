[Econometrics: records](../README.md) / [`appendix_a`](README.md)

### Theorem A.5

**Depends on:** Definition (A.6 matrix rank nonsingularity and inverse), Definition (A.8 determinant), Definition (A.14 generalized eigenvalues and eigenvectors), Theorem A.1

**Regime.** Deterministic; invertible p x p matrix B, invertible r x r matrix C, and p x r matrix A.

**Delivers.** Equality of non-zero generalized eigenvalues of (A.8) and (A.9) and the eigenvector transformation w = mu^{-1/2} C^{-1} A' v in (A.10).

**Statement.**
**Theorem A.5** Suppose that $𝑩$ and $𝑪$ are invertible $p \times p$ and $r \times r$ matrices, respectively, and $𝑨$ is $p \times r$. Then the generalized eigenvalue problems

$$
    \mathop{\mathrm{det}}\nolimits\left(\mu 𝑩-𝑨 𝑪^{-1} 𝑨^{\prime}\right)=0 \qquad (\text{A.8})
$$

and

$$
    \mathop{\mathrm{det}}\nolimits\left(\mu 𝑪-𝑨^{\prime} 𝑩^{-1} 𝑨\right)=0 \qquad (\text{A.9})
$$

have the same non-zero generalized eigenvalues. Furthermore, for any such generalized eigenvalue $\mu$, if $𝒗$ and $𝒘$ are the associated generalized eigenvectors of (A.8) and (A.9), then

$$
    𝒘=\mu^{-1 / 2} 𝑪^{-1} 𝑨^{\prime} 𝒗 . \qquad (\text{A.10})
$$

**Proof.**
Let ${\mu \neq 0}$ be an eigenvalue of (A.8). Using Theorem A.1.8

$$
    \begin{aligned}
    0 & =\mathop{\mathrm{det}}\nolimits\left(\mu 𝑩-𝑨 𝑪^{-1} 𝑨^{\prime}\right) \cr
    & =\frac{\mathop{\mathrm{det}}\nolimits(\mu 𝑩)}{\mathop{\mathrm{det}}\nolimits(𝑪)} \mathop{\mathrm{det}}\nolimits\left(𝑪-𝑨^{\prime}(\mu 𝑩)^{-1} 𝑨\right) \cr
    & =\frac{\mathop{\mathrm{det}}\nolimits(𝑩)}{\mathop{\mathrm{det}}\nolimits(𝑪)} \mathop{\mathrm{det}}\nolimits\left(\mu 𝑪-𝑨^{\prime} 𝑩^{-1} 𝑨\right) .
    \end{aligned}
$$

Since $\mathop{\mathrm{det}}\nolimits(𝑩) / \mathop{\mathrm{det}}\nolimits(𝑪) \neq 0$ this implies (A.10) holds. Hence $\mu$ is an eigenvalue of (A.9), as claimed.
We next show that (A.10) is an eigenvector of (A.9). Note that the solutions to (A.8) and (A.9) satisfy

$$
    𝑩 𝒗 \mu=𝑨 𝑪^{-1} 𝑨^{\prime} 𝒗 \qquad (\text{A.11})
$$

and

$$
    𝑪 𝒘 \mu=𝑨^{\prime} 𝑩^{-1} 𝑨 𝒘 \qquad (\text{A.12})
$$

and are normalized so that $𝒗^{\prime} 𝑩 𝒗=1$ and $𝒘^{\prime} 𝑪 𝒘=1$. We show that (A.10) satisfies (A.12). Using (A.10), we find that the left-side of (A.12) equals

$$
    𝑪\left(\mu^{-1 / 2} 𝑪^{-1} 𝑨^{\prime}\right) \mu=𝑨^{\prime} \mu^{1 / 2}=𝑨^{\prime} 𝑩^{-1} 𝑩 𝒗 \mu^{1 / 2}=𝑨^{\prime} 𝑩^{-1} 𝑨 𝑪^{-1} 𝑨^{\prime} 𝒗 \mu^{-1 / 2}=𝑨^{\prime} 𝑩^{-1} 𝑨 𝒘 .
$$

The third equality is (A.11) and the final is (A.10). This shows that (A.12) holds and thus (A.10) is an eigenvector of (A.9) as stated.

**Note (printed slip).** In the proof, the third line of the determinant display omits the scalar factor $\mu^{p-r}$ when $p\neq r$ (since $\mathop{\mathrm{det}}\nolimits(\mu 𝑩)=\mu^{p}\mathop{\mathrm{det}}\nolimits(𝑩)$ whereas factoring $\mu^{-1}$ from the $r\times r$ matrix extracts $\mu^{-r}$), though ${\mu\neq 0}$ leaves the conclusion unaffected.

**Note (printed slip).** In the proof, the sentence following the determinant display prints 'this implies (A.10) holds'; read '(A.9) holds'.

**Note (printed slip).** In the proof, the final display prints $𝑪(\mu^{-1/2}𝑪^{-1}𝑨^{\prime})\mu = 𝑨^{\prime}\mu^{1/2}$ in its first two expressions, omitting the eigenvector $𝒗$; read $𝑪(\mu^{-1/2}𝑪^{-1}𝑨^{\prime}𝒗)\mu = 𝑨^{\prime}𝒗\mu^{1/2}$.

**Note (addendum).** Mathematical completion (audit of proof, non-vanishing of $𝒘$, and symmetry/positivity hypotheses for normalization): Compare Johansen (1995, Lemma A.9). (1) *Spectrum and multiplicities*: For arbitrary nonsingular $𝑩 \in ℝ^{p \times p}$, nonsingular $𝑪 \in ℝ^{r \times r}$, and $𝑨 \in ℝ^{p \times r}$, the corrected determinant identity (see printed-slip note) via items 2 and 8 of `Theorem A.1` for ${\mu \ne 0}$ is $\mathop{\mathrm{det}}\nolimits(\mu 𝑩 - 𝑨𝑪^{-1}𝑨^{\prime}) = \frac{\mathop{\mathrm{det}}\nolimits(\mu 𝑩)}{\mathop{\mathrm{det}}\nolimits(𝑪)}\mathop{\mathrm{det}}\nolimits(𝑪 - 𝑨^{\prime}(\mu 𝑩)^{-1}𝑨) = \mu^{p-r}\frac{\mathop{\mathrm{det}}\nolimits(𝑩)}{\mathop{\mathrm{det}}\nolimits(𝑪)}\mathop{\mathrm{det}}\nolimits(\mu 𝑪 - 𝑨^{\prime}𝑩^{-1}𝑨)$, proving that (A.8) and (A.9) share the exact same non-zero generalized eigenvalues $\mu \in ℂ \setminus \lbrace0\rbrace$ with identical algebraic multiplicities. (2) *Non-zero eigenvector check*: To conclude that $𝒘 := \mu^{-1/2}𝑪^{-1}𝑨^{\prime}𝒗$ in (A.10) is a genuine generalized eigenvector of (A.9), one must also verify $𝒘 \ne 𝟎$ (omitted in the printed proof): from (A.11), $𝑩𝒗\mu = 𝑨𝑪^{-1}𝑨^{\prime}𝒗 = \mu^{1/2}𝑨𝒘$; if $𝒘 = 𝟎$, then ${\mu \ne 0}$ and invertibility of $𝑩$ force $𝒗 = 𝟎$, contradicting $𝒗 \ne 𝟎$! (3) *Real* $\mu^{-1/2}$ *and normalization* $𝒘^{\prime}𝑪𝒘 = 1$: Under mere invertibility of $𝑩$ and $𝑪$, a non-zero root $\mu$ can be negative or complex so $\mu^{-1/2} \notin ℝ$ (e.g., $p = r = 1, A = 1, B = 1, C = -1$ gives $\mu = -1$), and $𝒘^{\prime}𝑪𝒘$ need not equal ${1}$ when $𝑪 \ne 𝑪^{\prime}$. Under Johansen's canonical-correlation hypotheses $𝑩 \gt 0$ and $𝑪 \gt 0$ (hence $𝑩 = 𝑩^{\prime}, 𝑪 = 𝑪^{\prime}$, $𝑪^{-1} \gt 0$, and $𝑨𝑪^{-1}𝑨^{\prime} \ge 0$ by `Theorem A.4`), every non-zero generalized eigenvalue satisfies $\mu = (𝒗^{\prime}𝑨𝑪^{-1}𝑨^{\prime}𝒗)/(𝒗^{\prime}𝑩𝒗) \gt 0$ so $\mu^{-1/2} \in (0, \infty)$ is real, and if $𝒗^{\prime}𝑩𝒗 = 1$, then symmetry $(𝑪^{-1})^{\prime} = 𝑪^{-1}$ and (A.11) yield $𝒘^{\prime}𝑪𝒘 = \mu^{-1}𝒗^{\prime}𝑨(𝑪^{-1})^{\prime}𝑪𝑪^{-1}𝑨^{\prime}𝒗 = \mu^{-1}𝒗^{\prime}𝑨𝑪^{-1}𝑨^{\prime}𝒗 = \mu^{-1}𝒗^{\prime}(𝑩𝒗\mu) = 𝒗^{\prime}𝑩𝒗 = 1$ (defining a bijection onto $𝑪$-normalized eigenvectors of (A.9) with inverse $𝒗 = \mu^{-1/2}𝑩^{-1}𝑨𝒘$).

**Note.** The sentence preceding the theorem attributes this dual generalized eigenvalue result to Lemma A.9 of Johansen (1995). Section A.14 Generalized Eigenvalues. Source passage: Appendix_A/Appendix_A.md, lines 621-637; proof lines 639-668; manuscript p. 968.

**Note (references).** (1) Johansen, Soren (1995): *Likelihood-Based Inference in Cointegrated Vector Auto-Regressive Models*, Oxford University Press. · [DOI 10.1093/0198774508.001.0001](https://doi.org/10.1093/0198774508.001.0001)

**Note (machine verification):** [Lean 4 proof](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L1160-L1390). Also: [`theorem_A_5_roundtrip`](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L1392-L1416), [`theorem_A_5_eigvec_isUnit`](../../../lean/Hansen_METRICS/AppA/FactorizationsExtremaAndNorms.lean#L1418-L1451)
