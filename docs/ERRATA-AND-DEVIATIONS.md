# Errata and deviations

This record explains every intentional difference between the Lean statements of this formalization and the printed paper.

**Source and locations.** The formalization follows H. Dong, Z. Yang and H. Zhu, *The conductivity problem with imperfect bonding interfaces and finite internal conductivities*, arXiv:2610.05708v1. The version used here is arXiv:2610.05708v1, the authors' submitted manuscript (48 pages). Locations are given by the page numbers and by the theorem, lemma, proposition and equation numbers printed in that manuscript. For the errata the LaTeX label is also given, so that the location can be found in a renumbered version. Citations in brackets, such as [19], refer to the paper's bibliography.

**Errata and deviations.** An item is an *erratum* only when a printed assertion is false. Each erratum below gives a counterexample or an inconsistency and states how the Lean statement corrects it. Every other difference is a *deviation*: a scope limit, a convention, the interpretation of an undefined or ambiguous phrase, a reformulation, or a weakening chosen because the printed proof does not establish the printed claim (in that case the printed claim is not known to be false). Doubtful items are listed as deviations. Arguments that the formal proofs supply where the printed proofs are incomplete, and the published results that the formal proofs rely on, are described in the section on the proof route. They do not change any statement.

**Counting.** The table counts the numbered entries of the two lists below. One entry may cover several places (for example, Deviation 8 covers Theorems 1.1, 1.4 and 1.5). Purely editorial misprints that do not change a mathematical assertion are not listed. The proof-route section is not counted.

**Revised version of the paper.** The authors have prepared a revised version (arXiv:2610.05708v2, to be posted). The formalization still follows v1, and all locations below refer to v1; numbers of results and equations in this paragraph are those of v1 unless marked v2. The revision affects this record as follows.

| Item | Status in v2 | Change needed in Lean |
|---|---|---|
| Erratum 1 (Proposition 5.1) | Corrected: $C$ now depends on $n$, $\sigma$, $s$ and $R_0$, and in (i) and (iii) also on $\gamma$ through positive lower bounds of $\lvert 1+\sigma-2s-\min(\alpha,1)\rvert$ and $\lvert 1+\sigma-2s-\min(\alpha_0,1)\rvert$. | None |
| Erratum 2 (Lemma 5.3) | Corrected: v2 assumes $0 \le s \le 1/2$. | None |
| Erratum 3 (Proposition 6.2) | Corrected: in (i), $C$ now also depends on $\gamma$ through a positive lower bound of $\lvert 1+\sigma-2s-\min(\alpha,1)\rvert$. | None |
| Erratum 4 (Lemma 7.2) | Corrected: v2 assumes $\varepsilon \in (0, 1/4)$. | None |
| Erratum 5 (Theorem 8.2) | Superseded: v2 states that the estimates of Theorem 1.5 hold with $\gamma$ replaced by $\bar\gamma$. In particular, the gradient is bounded at the critical value $\bar\gamma = 2/(n\mu)$, with no logarithm. | The v2 statement is stronger than `thm_variable_general`, which proves the logarithmic bound under $R_0 \le 1$. It is not yet formalized. |
| Deviation 2 (outer domain and boundary datum) | v2 adds the standing assumption that $\Omega$, $\mathcal{D}_1$ and $\mathcal{D}_2$ are bounded $C^{1,\beta_0}$ domains and $\varphi \in C^{1,\beta_0}(\partial\Omega)$ for some $\beta_0 \in (0,1)$, and it removes the condition $\varphi \in C^{1,1}$ from the symmetry assumption before Theorem 1.1. | Optional: the Lean hypotheses ($C^{1,1}$ boundary and datum) are stronger than those of v2. |
| Deviation 4 (Lemma 2.3) | v2 states the lemma under the standing assumption above, with (2.6) in $C^{1,\beta_0}$. It adds the estimate (2.7) of v2: if $k_1, k_2 \ge k_0 \gt 0$, then $\lVert u\rVert_{C^{1,\beta_0}}$ on $\lbrace x \in \widetilde\Omega\setminus\Omega_{R_0/2} : \mathrm{dist}(x,\partial\Omega) \gt 1/2\rbrace$ is at most $C\lVert\varphi\rVert_{L^\infty(\partial\Omega)}$, with $C$ depending also on $k_0$. | None: `preliminary_local_regularity` plays the same role in the formal proofs. |
| Deviation 5 (Theorem 3.1) | v2 adds the hypothesis $\lvert x_0'\rvert + 4r \le R_0$, so that all printed regions are defined. | None: the Lean statement asserts the estimates under the weaker condition $\lvert x_0'\rvert + 2r \le R_0$. |
| Deviation 6 (Lemma 4.1) | v2 assumes (1.8) for some $\mu \gt 0$. | None: the Lean statement holds for every $\mu \gt 0$. |
| Deviation 9 (Theorem 1.2) | v2 states that $c$, $C$ and a threshold $\varepsilon_0$ depend on $n$, $k_1$, $k_2$, $\gamma$ and $\mu$, and that the lower bounds hold for $\varepsilon \in (0,\varepsilon_0)$. It also states that for $\mu \ge 3$ the configuration does not satisfy $\mathrm{dist}(\mathcal{D}_1\cup\mathcal{D}_2,\partial\Omega) \gt 1$, which is not needed, since by scaling one may assume $\mu = 1$. | None: the Lean statement now agrees with v2 in its constants and is stronger in covering every $\varepsilon \in (0, 1/(4\mu))$. |
| Deviation 10 (Lemma 5.5) | v2 states that for $n = 2$, $\beta$ and $C$ also depend on an upper bound of $\gamma$, as in the Lean statement. For $n \ge 3$ in the symmetric clause, v2 states that $\beta$ depends only on $n$, $\sigma$ and $\beta_0$. | Optional: the Lean statement lets $\beta$ depend on $\gamma$ for $n \ge 3$, which is weaker than v2. |
| Deviation 12 (Theorems 8.1, 8.2) | v2 states that $C$ also depends on $\lVert\gamma_1\rVert_{C^{1,1}(\partial\mathcal{D}_1)}$ and $\lVert\gamma_2\rVert_{C^{1,1}(\partial\mathcal{D}_2)}$, as in the Lean statements. | None |
| Gap 1 (proof of Lemma 5.5, use of (2.6)) | Corrected: the v2 proof uses (2.7) of v2, with $\lVert\varphi\rVert_{L^\infty(\partial\Omega)}$ on the right. | None |
| Gap 2 (proof of Lemma 5.5, (5.26)) | Corrected: v2 cites (3.1), applies it at the points of $\Omega_{R_0/2}$ where Theorem 3.1 applies, treats the remaining points of $\Omega_{R_0/2}$ by local estimates (the gap there is bounded below by (1.5)), and uses (2.7) of v2 in $\Omega_{R_0}\setminus\Omega_{R_0/2}$. | None |
| Gap 3 (proof of Lemma 7.2) | Corrected in the statement: v2 states that $C_1$ depends only on $n$ when $n \ge 3$ (since $\alpha$ is bounded below by a positive constant depending only on $n$) and also on $\gamma$ when $n = 2$. | None: the Lean statement, with $C_1$ depending only on $n$, is stronger. |
| Gap 4 (proof of Theorem 1.2) | Corrected in the statement: see Deviation 9 above. | None |
| Remark 1.3 | v2 restricts the statement about $\gamma \to \infty$ to $n \ge 3$ and states that for $n = 2$ the constant in (1.13) also depends on an upper bound of $\gamma$. | None (outside scope) |
| Remark 1.6 (new in v2) | Theorems 1.4 and 1.5 for perfectly conducting inclusions. | None (outside scope) |

**Main theorems.** The main results are Theorems 1.1, 1.2, 1.4 and 1.5, formalized as `PaperFormalization.Section5.thm_upperbound`, `PaperFormalization.Section7.main_thm`, `PaperFormalization.Section6.thm_upperbound_3` and `PaperFormalization.Section5.thm_upperbound_2`. Each of them depends on the standard axioms `propext`, `Classical.choice` and `Quot.sound` and on the seven external inputs listed under [External inputs](#external-inputs). Each external input is a Lean `axiom` that states a published result. No erratum affects the statement of a main theorem. The errata concern Propositions 5.1 and 6.2, Lemmas 5.3 and 7.2 and Theorem 8.2. Where the formal proofs of the main theorems use these results, the corrected forms suffice. The formal main theorems differ from the printed ones only by the deviations below. The most visible one is that the constants of Theorem 1.2 may depend on $\gamma$ (Deviation 9).

Of the 22 numbered results, 9 are proved from the standard axioms alone and 13 also use some of the external inputs; see [Which results use which inputs](#which-results-use-which-inputs).

| Source | Errata | Deviations |
|---|---|---|
| Dong–Yang–Zhu, arXiv:2610.05708v1 | 5 | 12 |

## Dong, Yang and Zhu, arXiv:2610.05708v1

Notation is that of the paper. In Sections 5–7, $B_R$ is the ball of radius $R$ in $\mathbb{R}^{n-1}$. For $n = 2$ it is the interval $(-R, R)$, and averages over $\partial B_R = \lbrace -R, R\rbrace$ are averages of the two endpoint values. The exponents $\alpha$ and $\alpha_0$ are given by (5.1)–(5.2), that is, (1.10) and (1.16) with $\mu = 1$.

### Errata

| # | Location | Kind | Lean statement |
|---|---|---|---|
| 1 | pp. 21–22, Proposition 5.1 | False as stated (constant dependence) | [`section5_reduced_decay_gap_controlled`](../PaperFormalization/Frozen/Section5ReducedDecay.lean) |
| 2 | p. 22, Lemma 5.3 | Missing hypothesis (false for negative s) | [`section5_inhomogeneous_nonnegative_s`](../PaperFormalization/Frozen/Section5InhomogeneousBound.lean) |
| 3 | p. 35, Proposition 6.2, case (i) | False as stated (constant dependence) | [`section6_reduced_decay_2d_gap_controlled`](../PaperFormalization/Frozen/Section6ReducedDecay.lean) |
| 4 | p. 36, Lemma 7.2, (7.5) | Missing hypothesis (false for large ε) | [`radial_ode_solution_lower_barrier_and_two_sided_bounds`](../PaperFormalization/Frozen/RadialODEBounds.lean) |
| 5 | p. 45, Theorem 8.2, critical case | False as stated (missing term or hypothesis) | [`thm_variable_general`](../PaperFormalization/Frozen/Section8VariableGeneral.lean) |

1. **pp. 21–22, Proposition 5.1 (label `prop_grad_v_bar_control`), estimates (5.5)–(5.7).** *False as stated: the constant depends on more than the printed parameters.*

   *Printed.* For $n \ge 2$, $0 \le s \le 1/2$, $\gamma \gt 0$, $\sigma \gt 0$, $\varepsilon \gt 0$ and a solution $\bar v \in H^1(B_{R_0})$ of $\mathrm{div}((\varepsilon+|y'|^2)\nabla \bar v) - 2\gamma^{-1}\bar v = \mathrm{div} F + G$ with (5.4), "there exists a positive constant $C$ depending only on $n$, $\sigma$, $s$, but independent of $\varepsilon$" such that for every $R \in (0, R_0/2)$: (i) (5.5) holds if $1+\sigma-2s \ne \min(\alpha,1)$; (ii) (5.6) holds if $1+\sigma-2s = \min(\alpha,1)$; (iii) (5.7) holds if $1+\sigma-2s \ne \min(\alpha_0,1)$.

   *Why it is false.* The constant must also depend on $R_0$. In (i) and (iii) it must also depend on the distance from $1+\sigma-2s$ to $\min(\alpha,1)$, resp. $\min(\alpha_0,1)$, and this distance varies with $\gamma$. Take $n = 2$.

   - *Distance to resonance.* Let $\sigma = 1/2$ and $s = 1/4$, so that $1+\sigma-2s = 1$, and let $R_0 = 1$ and $F = 0$. For an integer $j \ge 10$ put $\delta = 1/j$, $\alpha = 1-\delta$ and $\gamma = 2/(\alpha(\alpha+1))$. Then $\gamma \gt 1$, (5.1) gives exactly this $\alpha$, and $\alpha_0 = \alpha$. Put also $\varepsilon = j^{-2j}$, $A(t) = \varepsilon + t^2$, $K = (1+\varepsilon)^{-\delta/2}$ and

     $$\bar v(t) = \frac{t\,\big(A(t)^{-\delta/2} - K\big)}{\delta}, \qquad G(t) = -\delta\varepsilon\, t\, A(t)^{-\delta/2-1} - (3-\delta)\,K\,t .$$

     Direct differentiation gives $((\varepsilon+t^2)\bar v')' - 2\gamma^{-1}\bar v = G$. The function $\bar v$ is smooth and odd, and $\bar v(\pm 1) = 0$. Using $\delta\varepsilon^{-\delta/2} = 1$ one finds $\lVert G\rVert_{\varepsilon,-1/2,1/4,B_1} \le 4$ for every $j$. Since $1 \ne \min(\alpha,1) = \alpha$, case (i) applies with $\tilde\alpha = \alpha$ and a vanishing boundary term, and it would give $|\bar v(R)| \le 4C R^{\alpha}$. At $R = e^{-j}$ one has $\varepsilon/R^2 = (e/j)^{2j} \lt 1$, and

     $$\frac{|\bar v(R)|}{R^{\alpha}} = j\,\Big(\big(1+\varepsilon/R^2\big)^{-\delta/2} - K e^{-1}\Big) \ge j\,\big(\tfrac{1}{2} - e^{-1}\big) \to \infty .$$

     Here $1 \lt \gamma \lt 6/5$, $\varepsilon \lt 1/4$ and $R_0 = 1$ throughout, so (5.5) fails even if $C$ may depend on $R_0$ and on bounds for $\gamma$. Only a dependence on $\gamma$ itself, through the distance from $1+\sigma-2s$ to $\min(\alpha,1)$, removes the contradiction, and the printed list of dependencies does not contain it. The printed proof of (5.7) (p. 25) sums a geometric series with ratio $2^{\min(\alpha_0,1)-1-\sigma+2s}$, and the resulting bound degenerates as $1+\sigma-2s$ approaches $\min(\alpha_0,1)$. Remark 1.3 (pp. 7–8) likewise describes the constants of Theorem 1.1 as depending on positive lower bounds of $1-\gamma\mu$ and $\gamma\mu-1$. The same family violates (5.7), because $(\varepsilon+R^2)^{\alpha/2} \le \sqrt{2}\, R^{\alpha}$ here.
   - *Radius.* Let $\gamma = 1$ (so $\alpha = \alpha_0 = 1$), $\sigma = 1/2$, $s = 0$, $F = G = 0$, and $\bar v(t) = t$, which is a solution. Case (i) at $R = R_0/4$ reads $R \le C R_0 R$, so $C \ge 1/R_0$. No constant independent of $R_0$ satisfies this. With $s = 1/4$, case (ii) gives $C \ge 1/(R_0 \log 4)$ in the same way. Proposition 6.2 does list $R_0$ among the dependencies.

   These counterexamples are mathematical computations, not Lean theorems. The paper attributes case (i) to [19] (p. 23); the statement in [19] has not been checked.

   *Correction in Lean.* The Lean statement fixes positive numbers $\delta$ and $\delta_0$ before $C$. The constant $C$ depends on $n$, $\sigma$, $s$, $R_0$, $\delta$ and $\delta_0$, and it is uniform in $\varepsilon$ and $\gamma$. The statement asserts (5.5) when $|1+\sigma-2s - \min(\alpha,1)| \ge \delta$, (5.7) when $|1+\sigma-2s - \min(\alpha_0,1)| \ge \delta_0$, and (5.6) as printed.

   *Effect.* For a fixed $\gamma$ in a nonresonant case, this gives the printed estimate with a constant that may depend on $\gamma$. The corrected proposition is used, through Lemma 5.5, in the formal proofs of the main theorems and of Theorems 8.1 and 8.2. The printed constants of Theorems 1.1, 1.4 and 1.5 already depend on $\gamma$, so those statements are unaffected; for Theorems 8.1 and 8.2 see Deviation 12. The constants of Theorem 1.2 are discussed in Deviation 9. See `PaperFormalization.Section5.section5_reduced_decay_gap_controlled` in [Section5ReducedDecay.lean](../PaperFormalization/Frozen/Section5ReducedDecay.lean).

2. **p. 22, Lemma 5.3 (label `lemma_v2`).** *Missing hypothesis: false for negative $s$.*

   *Printed.* "For $n \ge 2$, $s \le 1/2$, $\sigma \gt 0$, and $\varepsilon \gt 0$": if $F, G$ satisfy (5.4) with $B_1$ in place of $B_{R_0}$, and $v_2 \in H^1_0(B_1)$ solves $\mathrm{div}((\varepsilon+|y'|^2)\nabla v_2) - 2\gamma^{-1}v_2 = \mathrm{div}F + G$, then $\lVert v_2\rVert_{L^\infty(B_1)} \le C(\lVert F\rVert_{\varepsilon,\sigma,s,B_1} + \lVert G\rVert_{\varepsilon,\sigma-1,s,B_1})$, "where $C \gt 0$ depends only on $n$, $\sigma$, and $s$, and is in particular independent of $\varepsilon$". The lemma is quoted from [19, Lemma 6.3]; its form in [19] has not been checked.

   *Counterexample.* Take $n = 2$, $\gamma = 1$, $\sigma = 1$, $s = -1$, $\varepsilon \ge 1$, $F = 0$, $v_2(t) = \varepsilon(1-t^2) \in H^1_0(-1,1)$ and $G(t) = -2\varepsilon^2 - 2\varepsilon - 4\varepsilon t^2$. Then $((\varepsilon+t^2)v_2')' - 2v_2 = G$. Moreover $\lVert G\rVert_{\varepsilon,0,-1,B_1} = \sup_{|t| \lt 1} |G(t)|/(\varepsilon+t^2)^2 \le 4$, while $\lVert v_2\rVert_{L^\infty(B_1)} = \varepsilon$. So $C \ge \varepsilon/4$ for every $\varepsilon \ge 1$. This is a mathematical computation, not a Lean theorem.

   *Correction in Lean.* The Lean statement assumes $0 \le s \le 1/2$, which is the range of Propositions 5.1 and 6.2, in whose proofs the lemma is used. The constant $C$ depends only on $n$, $\sigma$ and $s$, and it is uniform in $\varepsilon$ and $\gamma$. The corrected lemma is proved from the standard axioms alone.

   *Effect.* No other statement is affected. See `PaperFormalization.Section5.section5_inhomogeneous_nonnegative_s` in [Section5InhomogeneousBound.lean](../PaperFormalization/Frozen/Section5InhomogeneousBound.lean).

3. **p. 35, Proposition 6.2 (label `prop_grad_v_bar_control_2d`), case (i).** *False as stated: the constant depends on more than the printed parameters.*

   *Printed.* For $n = 2$, $0 \le s \le 1/2$, $\gamma \gt 0$, $\sigma \gt 0$ and $\varepsilon \gt 0$, "a positive constant $C$ depending only on $n$, $\sigma$, $s$, $R_0$, but independent of $\varepsilon$" such that for every $R \in (0, R_0/2)$: (i) if $1+\sigma-2s \ne \min(\alpha,1)$, the averaged $L^2$ norm of $\bar v - \bar v(0)$ on $\partial B_R$ is at most $C$ times the data and boundary terms times $R^{\tilde\alpha}$.

   *Why it is false.* The first family of Erratum 1 ($\sigma = 1/2$, $s = 1/4$, $R_0 = 1$, $\gamma \downarrow 1$) also violates (i). There $\bar v$ is odd, so $\bar v(0) = 0$ equals the average over $\partial B_R$, and (i) reads exactly as (5.5). The constant must depend on the distance from $1+\sigma-2s$ to $\min(\alpha,1)$. As in Erratum 1, this is a dependence on $\gamma$ itself; in the family $\gamma$ stays in $(1, 6/5)$. This matters only when $\sigma \le 2s$, since otherwise $1+\sigma-2s \gt 1 \ge \min(\alpha,1)$ with a fixed gap.

   *Correction in Lean.* A positive number $\delta$ is fixed before $C$. The constant $C$ depends on $n$, $\sigma$, $s$, $R_0$ and $\delta$, and it is uniform in $\varepsilon$ and $\gamma$. Case (i) is asserted when $|1+\sigma-2s-\min(\alpha,1)| \ge \delta$, and case (ii) is kept as printed. The corrected proposition is proved from the standard axioms alone.

   *Effect.* The statement of Theorem 1.4 is unaffected. See `PaperFormalization.Section6.section6_reduced_decay_2d_gap_controlled` in [Section6ReducedDecay.lean](../PaperFormalization/Frozen/Section6ReducedDecay.lean).

4. **p. 36, Lemma 7.2 (label `lemma_subsolution`), estimate (7.5).** *Missing hypothesis: false for large $\varepsilon$.*

   *Printed.* "For $\varepsilon \gt 0$, $\gamma \gt 1$, $n \ge 2$", with $h$ the solution of (7.2) given by Lemma 7.1: the lower bound (7.4) holds, and "for some positive constants $C_1$, $C_2$ depending only on $n$", $C_1\varepsilon^{(\alpha-1)/2} r \le h(r) \le C_2\varepsilon^{(\alpha-1)/2} r$ for $r \in (0, \min(1/2, 4\sqrt{\varepsilon}))$.

   *Inconsistency.* Take $n = 2$ and $\gamma = 8/3$, so that $\alpha = 1/2$ by (5.1). Given $C_2$, let $\varepsilon = (2C_2+1)^4$ and $r = 1/4$; this $r$ is allowed because $4\sqrt{\varepsilon} \ge 4$. The upper bound in (7.5) gives $h(1/4) \le C_2/(4(2C_2+1)) \lt 1/8$. But (7.3) in Lemma 7.1 gives $h(1/4) \gt 1/4$. The lemma states $\varepsilon \gt 0$, whereas Lemma 7.3 states $\varepsilon \in (0,1/4)$ explicitly, and the printed proof treats $\varepsilon \ge 1/64$ without an upper bound. This is a mathematical computation, not a Lean theorem. Lemma 7.1, including (7.3), is proved in Lean as `PaperFormalization.exists_unique_radial_ode_solution_with_bounds` in [RadialODE.lean](../PaperFormalization/Frozen/RadialODE.lean).

   *Correction in Lean.* (7.4) is kept for every $\varepsilon \gt 0$. (7.5) is asserted for $0 \lt \varepsilon \lt 1/4$, with $C_1$ and $C_2$ depending only on $n$ and chosen before $\varepsilon$ and $\gamma$. The corrected lemma is proved from the standard axioms alone.

   *Effect.* Theorem 1.2 is not affected. After the normalization $\mu = 1$ of Section 7 its range is $0 \lt \varepsilon \lt 1/4$, and its formal proof uses the corrected lemma. See `PaperFormalization.radial_ode_solution_lower_barrier_and_two_sided_bounds` in [RadialODEBounds.lean](../PaperFormalization/Frozen/RadialODEBounds.lean).

5. **p. 45, Theorem 8.2, critical case $\bar\gamma = 2/(n\mu)$.** *False as stated: a term or a hypothesis is missing.*

   *Printed.* "when $\bar\gamma = 2/(n\mu)$, $|\nabla u(x)| \le C\lVert\varphi\rVert_{L^\infty(\partial\Omega)}|\log(\varepsilon+|x'|^2)|$ in $\Omega_{R_0/2}$". Here $C$ is "a positive universal constant ... depending on $\bar\gamma$", and the theorem covers every $\varepsilon \in (0, R_0/4)$.

   *Why it is false.* The right side vanishes where $\varepsilon + |x'|^2 = 1$. The paper imposes no smallness of $R_0$ (it is any number for which the graph description holds, p. 5), and the critical bounds of Theorems 1.1 and 8.1 carry the term $+1$ (p. 7). Take $n = 3$. Let $\mathcal{D}_1$ and $\mathcal{D}_2$ be balls of radius $10$ centred at $(0', \pm(10+\varepsilon/2))$, so that (1.4)–(1.6), (1.8) and (1.9) hold on $|x'| \lt R_0 = 3$ with $\mu = 1/10$. Let $\Omega = B_{100}$, take constant bonding parameters $\gamma_1 = \gamma_2 = 20/3$ (so that $\bar\gamma = 2/(n\mu)$), $\varepsilon = 1/100$ and $\varphi = x_1$. Then (8.2) is (1.3) with $\gamma = 20/3$, which has a solution by Lemma 2.2. The set $S = \lbrace x \in \Omega_{3/2} : |x'|^2 = 99/100\rbrace$ is a nonempty connected piece of a smooth hypersurface in $\widetilde\Omega$, and the printed bound forces $\nabla u_+ = 0$ on $S$. So $u_+$ equals a constant $c$ on $S$, and $u_+ - c$ has zero Cauchy data on $S$. By unique continuation for harmonic functions, $u_+ \equiv c$ in the connected set $\widetilde\Omega$. This contradicts $u_+ = x_1$ on $\partial\Omega$. This is a mathematical argument, not a Lean theorem. The example needs $R_0 \gt (\sqrt{17}-1)/2 \approx 1.56$; the hypothesis $R_0 \le 1$ of the Lean statement is sufficient, not claimed to be sharp.

   *Correction in Lean.* The hypothesis $R_0 \le 1$ is added and the printed logarithm is kept. Then $\varepsilon + |x'|^2 \lt R_0/4 + R_0^2/4 \le 1/2$ in $\Omega_{R_0/2}$, so $|\log(\varepsilon+|x'|^2)| \ge \log 2$. The printed bound is then equivalent, up to the constant, to $|\nabla u(x)| \le C\lVert\varphi\rVert_{L^\infty(\partial\Omega)}(1 + |\log(\varepsilon+|x'|^2)|)$, the form of the critical bounds in (1.12) and Theorem 8.1, up to the factor $1/k_1+1/k_2$ there.

   *Effect.* Only Theorem 8.2 is affected. The critical bounds of Theorems 1.1, 1.4 and 8.1 contain the term $+1$ and are unaffected. See `PaperFormalization.Section8.thm_variable_general` in [Section8VariableGeneral.lean](../PaperFormalization/Frozen/Section8VariableGeneral.lean).

### Deviations

| # | Location | Kind | Lean statement |
|---|---|---|---|
| 1 | p. 2 and pp. 5–6: inclusions and contact geometry | Interpretation | hypotheses of [`thm_upperbound`](../PaperFormalization/Frozen/Section5UpperBound.lean) and the other results built on (1.3) |
| 2 | pp. 7–8: outer domain and boundary datum of the main results | Scope | [`thm_upperbound_3`](../PaperFormalization/Frozen/Section6UpperBound.lean), [`thm_upperbound_2`](../PaperFormalization/Frozen/Section5UpperBound2.lean) |
| 3 | pp. 9–10, Lemmas 2.1 and 2.2 | Scope, interpretation | [`maximum_principle`](../PaperFormalization/Frozen/Section2MaximumPrinciple.lean), [`variational_equivalence_and_unique_solvability`](../PaperFormalization/Frozen/Section2VariationalEquivalence.lean) |
| 4 | p. 11, Lemma 2.3 | Reformulation | [`preliminary_regularity`](../PaperFormalization/Frozen/Section2PreliminaryRegularity.lean) |
| 5 | p. 12, Theorem 3.1 | Interpretation (undefined regions) | [`section3_local_estimates`](../PaperFormalization/Frozen/Section3LocalEstimates.lean) |
| 6 | p. 20, Lemma 4.1 | Interpretation | [`dimensional_reduction`](../PaperFormalization/Frozen/Section4DimensionalReduction.lean) |
| 7 | All results: solutions, representatives, norms | Convention | [`is_robin_solution`](../PaperFormalization/Frozen/Section2RobinSolution.lean), [`section5WeightedNorm`](../PaperFormalization/Frozen/Section5WeightedNorm.lean) |
| 8 | pp. 7–8, Theorems 1.1, 1.4, 1.5: constants | Constant dependence | [`thm_upperbound`](../PaperFormalization/Frozen/Section5UpperBound.lean), [`thm_upperbound_3`](../PaperFormalization/Frozen/Section6UpperBound.lean), [`thm_upperbound_2`](../PaperFormalization/Frozen/Section5UpperBound2.lean) |
| 9 | p. 7, Theorem 1.2 | Weakening (constants depend on γ) | [`main_thm`](../PaperFormalization/Frozen/Section7Optimality.lean) |
| 10 | p. 26, Lemma 5.5 | Weakening (symmetric clause for n = 2) | [`section5_uniform_holder`](../PaperFormalization/Frozen/Section5UniformHolder.lean) |
| 11 | p. 30, Lemma 5.6 | Reformulation (μ = 1) | [`section5_normalized_reduction`](../PaperFormalization/Frozen/Section5NormalizedReduction.lean) |
| 12 | pp. 43–45, Theorems 8.1 and 8.2 | Interpretation, constant dependence | [`thm_variable_symmetric`](../PaperFormalization/Frozen/Section8VariableSymmetric.lean), [`thm_variable_general`](../PaperFormalization/Frozen/Section8VariableGeneral.lean) |

1. **p. 2 (introduction) and pp. 5–6 (Section 1.2): the inclusions and the contact geometry.** *Interpretation.*

   *Printed.* "let $\Omega \subset \mathbb{R}^n$ contain two relatively strictly convex open sets $\mathcal{D}_1$ and $\mathcal{D}_2$ satisfying $\mathrm{dist}(\mathcal{D}_1\cup\mathcal{D}_2, \partial\Omega) \gt 1$", with $\varepsilon := \mathrm{dist}(\mathcal{D}_1, \mathcal{D}_2)$ (p. 2). Near the origin the facing boundaries are the graphs $x_n = \pm\varepsilon/2 + h_i(x')$, $|x'| \lt R_0$, with (1.4)–(1.6) (p. 5). A universal constant "depends only on $n$, $\gamma_0$, $k_0$, $\mu$, $\mathcal{D}_1$, $\mathcal{D}_2$, and $\Omega$" and is independent of $\varepsilon$ (p. 6). The phrase "relatively strictly convex" is not defined, and $\mathcal{D}_1$, $\mathcal{D}_2$ change with $\varepsilon$.

   *Choice.* Two bounded connected reference shapes are fixed whose closures meet in exactly one point. The inclusions $\mathcal{D}_1$ and $\mathcal{D}_2$ are these shapes translated apart by $\pm\varepsilon/2$ along the normal at that point, in arbitrary Euclidean coordinates centred at the gap. "Relatively strictly convex" is read as the local graph description (1.4)–(1.6) near the contact point; no global convexity is assumed. In Theorems 1.1, 1.4, 1.5, 8.1, 8.2 and Lemmas 5.5–5.6, the region between the two graphs over $|x'| \lt R_0$ is assumed to lie in $\widetilde\Omega$. Constants may depend on the reference shapes, and hence they do not depend on $\varepsilon$. The condition $\mathrm{dist}(\mathcal{D}_1\cup\mathcal{D}_2,\partial\Omega) \gt 1$ is assumed in Lemma 2.3, Lemmas 5.5–5.6 and Theorems 1.1, 1.4, 1.5, 8.1 and 8.2. Lemmas 2.1–2.2 assume only a positive distance (Deviation 3), and Theorem 1.2 does not assume it (Deviation 9).

   *Effect.* These conditions appear as hypotheses of the formal statements built on (1.3): the hypotheses on the reference shapes, on their contact and on the placement of the inclusions. See, for example, `PaperFormalization.Section5.thm_upperbound` in [Section5UpperBound.lean](../PaperFormalization/Frozen/Section5UpperBound.lean).

2. **pp. 7–8, Theorems 1.1, 1.4 and 1.5 (also Theorems 8.1–8.2 and Lemmas 5.5–5.6): the outer domain and the boundary datum.** *Scope: unstated hypotheses made explicit.*

   *Printed.* No regularity of $\Omega$ is stated for the main results. The condition "$\varphi \in C^{1,1}$" appears only in the symmetry assumption before Theorem 1.1 (p. 7), which Theorems 1.4 and 1.5 do not assume.

   *Choice.* In all these results $\Omega$ is a bounded connected open set with $C^{1,1}$ boundary, and $\varphi$ is the restriction to $\partial\Omega$ of a function that is $C^{1,1}$ on a neighbourhood of $\partial\Omega$. The oddness and symmetry assumptions are not added to Theorems 1.4, 1.5 and 8.2. The norm $\lVert\varphi\rVert_{L^\infty(\partial\Omega)}$ is the supremum over $\partial\Omega$ of this continuous representative.

   *Effect.* These are hypotheses of `PaperFormalization.Section6.thm_upperbound_3` in [Section6UpperBound.lean](../PaperFormalization/Frozen/Section6UpperBound.lean), of `PaperFormalization.Section5.thm_upperbound_2` in [Section5UpperBound2.lean](../PaperFormalization/Frozen/Section5UpperBound2.lean), and of the other results listed.

3. **pp. 9–10, Lemmas 2.1 and 2.2.** *Scope and interpretation.*

   *Printed.* "Let $n \ge 2$, $\Omega$, $\mathcal{D}_1$, and $\mathcal{D}_2$ be Lipschitz domains in $\mathbb{R}^n$." Lemma 2.1 concludes "$u \le \sup_{\partial\Omega}\varphi$ in $\Omega$" for a piecewise $H^1$ subsolution (2.2). Lemma 2.2 assumes $\varphi \in H^{1/2}(\partial\Omega)$ and states that $u$ minimizes (2.1) if and only if $u$ solves (1.3), and that the solution exists and is unique.

   *Choice.* The domain $\Omega$ is bounded. The sets $\Omega$, $\mathcal{D}_1$ and $\mathcal{D}_2$ are nonempty connected open sets with Lipschitz boundary, $\mathcal{D}_i \subset \Omega$, $\mathcal{D}_1$ and $\mathcal{D}_2$ have positive distance, and $\mathcal{D}_1 \cup \mathcal{D}_2$ has positive distance from $\partial\Omega$; this replaces the distance greater than 1 of the introduction. Connectedness of $\widetilde\Omega$ is not required. Solutions and subsolutions are understood through the weak (Green-form) identities and inequalities for piecewise $H^1$ functions, with Sobolev traces on $\partial\Omega$ and $\partial\mathcal{D}_i$. $H^{1/2}(\partial\Omega)$ is the set of traces of $H^1(\Omega)$ functions. The conclusion of Lemma 2.1 holds almost everywhere on each phase, with the pointwise supremum of $\varphi$ over $\partial\Omega$. The characterization of minimizers in Lemma 2.2 is stated for every piecewise $H^1$ function.

   *Effect.* As stated. See `PaperFormalization.Section2.maximum_principle` in [Section2MaximumPrinciple.lean](../PaperFormalization/Frozen/Section2MaximumPrinciple.lean) and `PaperFormalization.Section2.variational_equivalence_and_unique_solvability` in [Section2VariationalEquivalence.lean](../PaperFormalization/Frozen/Section2VariationalEquivalence.lean).

4. **p. 11, Lemma 2.3.** *Reformulation of the geometric constants and of the boundary norm.*

   *Printed.* "Let $n\ge2$, $\beta\in(0,1)$, $\Omega$, $\mathcal{D}_1$, and $\mathcal{D}_2$ be $C^{1,\beta}$ domains in $\mathbb{R}^n$. Let $\varphi\in C^{1,\beta}(\partial\Omega)$ ..." Then (2.4)–(2.6) hold with "a positive constant $C$, depending only on $n$, $\beta$, $\gamma_0$, $R_0$, $\mathcal{D}_1$, $\mathcal{D}_2$, and $\lVert\partial\Omega\rVert_{C^{1,\beta}}$". The paper does not define $\lVert\partial\Omega\rVert_{C^{1,\beta}}$ or $\lVert\varphi\rVert_{C^{1,\beta}(\partial\Omega)}$.

   *Choice.*
   - The dependence on $\lVert\partial\Omega\rVert_{C^{1,\beta}}$ is expressed through a radius $r_\Omega$ and a bound $M_\Omega$: near each of its points, $\partial\Omega$ is the graph of a $C^{1,\beta}$ function over a ball of radius $r_\Omega$, with $C^{1,\beta}$ norm at most $M_\Omega$. The inclusions are replaced by the fixed $C^{1,\beta}$ reference shapes of Deviation 1. The constant $C$ depends on $n$, $\beta$, $\gamma_0$, $R_0$, the reference shapes, $r_\Omega$ and $M_\Omega$. It is uniform over all such $\Omega$, over the placement of the inclusions and the gap $\varepsilon$, and over $c_1$ and $c_2$.
   - $\lVert\varphi\rVert_{C^{1,\beta}(\partial\Omega)}$ is the infimum of the $C^{1,\beta}(\mathbb{R}^n)$ norms of the $C^1$ functions on $\mathbb{R}^n$ that agree with $\varphi$ on $\partial\Omega$. Its equivalence with a norm defined through boundary charts is standard but is not formalized.
   - $\Omega$ is bounded and $\mathrm{dist}(\mathcal{D}_1\cup\mathcal{D}_2,\partial\Omega) \gt 1$.
   - (2.4) holds almost everywhere on each phase. (2.5) is stated for a representative of $u_-$ that is continuous on each $\overline{\mathcal{D}_i}$, and (2.6) for a $C^1$ representative of $u_+$.

   *Effect.* As stated. See `PaperFormalization.Section2.preliminary_regularity` in [Section2PreliminaryRegularity.lean](../PaperFormalization/Frozen/Section2PreliminaryRegularity.lean).

5. **p. 12, Theorem 3.1.** *Interpretation: some printed regions are undefined.*

   *Printed.* "for any $x_0\in\Omega_{R_0/2}$ and $r=\frac{1}{4}(\varepsilon+|x_0'|^2)^{1/2}$", the estimates (3.1) and (3.2) hold on $\Omega_{x_0,r}$ and $\Omega_{x_0,2r}$, with Hölder seminorms of $g_1$, $g_2$ over $\Gamma^\pm_{x_0,4r} := \Gamma_\pm\cap\overline{\Omega_{x_0,4r}}$. The sets $\Omega_{x_0,\rho}$ are defined only for $0 \lt \rho \le R_0 - |x_0'|$ (p. 5). For some centres with $|x_0'|$ close to $R_0/2$ (depending on $\varepsilon$ and $R_0$), the radii $2r$ and $4r$ exceed this bound.

   *Choice.* The estimates are asserted for the centres $x_0 \in \Omega_{R_0/2}$ with $|x_0'| + 2r \le R_0$, where $\Omega_{x_0,r}$ and $\Omega_{x_0,2r}$ are defined. Nothing is asserted for other centres. The boundary patches $\Gamma^\pm_{x_0,4r}$ are taken in graph representation over $\lbrace x' : |x'| \lt R_0,\ |x'-x_0'| \le 4r\rbrace$. The norm in (1.6) is $\sup|h_i| + \sup|\nabla h_i|$ plus the Lipschitz seminorm of $\nabla h_i$, summed over $i$. As printed, $C_1$ depends only on $n$, $\gamma_0$, $\beta$, $R_0$, $c_1$, $c_2$, and $C_2$ depends also on $\gamma$. The gradient bounds are for the $C^1$ representative of $u$ on $\Omega_{x_0,2r}$.

   *Effect.* For example, no centre qualifies when $\varepsilon \gt 4R_0^2$, which the hypothesis $\varepsilon \lt R_0/4$ allows if $R_0 \lt 1/16$. See `PaperFormalization.Section3.section3_local_estimates` in [Section3LocalEstimates.lean](../PaperFormalization/Frozen/Section3LocalEstimates.lean).

6. **p. 20, Lemma 4.1.** *Interpretation: the parameter $\mu$.*

   *Printed.* "Let $h_1,h_2\in C^{2,\sigma}$ satisfy (1.4)–(1.6)." The conclusion (4.6) contains $\mu$, and (4.7) contains $e^1 = h_1 - h_2 - \mu|y'|^2$ (defined in Section 4). The constant $C$ depends "only on $n$, $\gamma$, $\lVert h_1\rVert_{C^{2,\sigma}}$, and $\lVert h_2\rVert_{C^{2,\sigma}}$". The number $\mu$ is introduced in (1.8), which the lemma does not assume.

   *Choice.* $\mu \gt 0$ is a free parameter of the splitting. For every $\mu \gt 0$, (4.6) and (4.7) hold with $e^1 = h_1 - h_2 - \mu|y'|^2$ and the same constant $C$, which does not depend on $\mu$, $\varepsilon$, $c_1$ or $c_2$. The lemma holds for every $\varepsilon \gt 0$. Equation (4.6) is stated in weak form. The vertical averages are $L^2$ functions, the traces of $u$ on $\Gamma_\pm$ are Sobolev traces, the bounds (4.7) hold almost everywhere, and the maximum over $y_n$ in (4.7) is an essential supremum.

   *Effect.* As stated. See `PaperFormalization.Section4.dimensional_reduction` in [Section4DimensionalReduction.lean](../PaperFormalization/Frozen/Section4DimensionalReduction.lean).

7. **All results: solutions, representatives and norms.** *Convention.*

   *Printed.* The paper calls $u$ a piecewise $H^1$ solution of (1.3) when $u_+ \in H^1(\widetilde\Omega)$ and $u_- \in H^1(\mathcal{D}_1\cup\mathcal{D}_2)$ satisfy (1.3) (p. 5). It applies pointwise statements, point values such as $\bar v(0)$, and averages over spheres to $H^1$ functions, and it defines the weighted norm (5.3) as a supremum over all $y' \in \mathcal{D}$, the origin included (p. 21).

   *Choice.*
   - Solutions and subsolutions of (1.3), (1.7), (8.2) and of the reduced equations of Sections 5 and 6 are the weak (Green-form) identities and inequalities with Sobolev traces. Surface integrals use the $(n-1)$-dimensional Hausdorff measure.
   - Pointwise statements about $H^1$ functions are read almost everywhere, as in Lemma 7.3. Gradient estimates are stated for the $C^1$ representative of $u_+$ on $\widetilde\Omega$; its existence is part of each conclusion.
   - In Sections 5 and 6, the point value at the origin and the averages over spheres $\partial B_R$ with $R \lt R_0$ refer to a continuous representative whose existence is part of each conclusion. On $\partial B_{R_0}$ they refer to the $L^2$ radial trace.
   - The weighted norm (5.3) is the essential supremum over $\mathcal{D}\setminus\lbrace 0\rbrace$. Following Lean's convention for $L^\infty$ norms, it equals $+\infty$ when the weighted quotient is not almost everywhere strongly measurable; all functions to which the paper applies it are measurable.
   - Lean's conventions for division by zero and for real powers of non-positive numbers are not relied on: (5.3) excludes the origin, and elsewhere these operations are applied to positive quantities.
   - The $C^{2,\sigma}$ norm of a graph function is the sum of the suprema of the function and of its first and second derivatives and of the $\sigma$-Hölder seminorm of its second derivatives.

   *Effect.* These are the meanings of the statements. See `PaperFormalization.Section2.is_robin_solution` in [Section2RobinSolution.lean](../PaperFormalization/Frozen/Section2RobinSolution.lean) and `PaperFormalization.Section5.section5WeightedNorm` in [Section5WeightedNorm.lean](../PaperFormalization/Frozen/Section5WeightedNorm.lean).

8. **pp. 7–8, Theorems 1.1, 1.4 and 1.5 (also Lemmas 5.5–5.6 and Theorems 8.1–8.2): constants and the quadratic separation (1.5).** *Constant dependence.*

   *Printed.* Theorems 1.1 and 1.5 assert "a positive constant $C$, depending only on $n$, $\gamma$, $k_0$, $\mu$, $R_0$, $\lVert h_1\rVert_{C^{2,\sigma}}$, and $\lVert h_2\rVert_{C^{2,\sigma}}$", and Theorem 1.4 refers to Theorem 1.1. Their hypotheses list (1.4), (1.6), (1.8) and (1.9). The quadratic separation (1.5), with constant $c_1$, is a standing assumption of Section 1.2 that is used in the proofs.

   *Choice.* The constant $C$ is chosen after $n$, $\sigma$, $\mu$, $R_0$, $k_0$, $c_1$, the values of the two $C^{2,\sigma}$ norms, the reference shapes, $\Omega$ and $\gamma$. It is uniform in $\varepsilon \in (0, R_0/4)$, in $c_2$, in the constants implicit in the $O(\cdot)$ terms of (1.8)–(1.9), in the placement of the inclusions, in $k_1, k_2 \ge k_0$, and in $\varphi$ and $u$. Condition (1.5) is assumed explicitly. The additional dependence on $\sigma$, $c_1$, the reference shapes and $\Omega$ is consistent with the paper's convention that universal constants may depend on $\mathcal{D}_1$, $\mathcal{D}_2$ and $\Omega$ (p. 6). In Theorem 1.1 a single index $j$ serves all symmetry assumptions: $\widetilde\Omega$ and $\Omega_{R_0}$ are symmetric in $x_j$, and $\varphi$ and both phases of $u$ are odd in $x_j$.

   *Effect.* As stated. See `PaperFormalization.Section5.thm_upperbound` in [Section5UpperBound.lean](../PaperFormalization/Frozen/Section5UpperBound.lean), `PaperFormalization.Section6.thm_upperbound_3` in [Section6UpperBound.lean](../PaperFormalization/Frozen/Section6UpperBound.lean) and `PaperFormalization.Section5.thm_upperbound_2` in [Section5UpperBound2.lean](../PaperFormalization/Frozen/Section5UpperBound2.lean).

9. **p. 7, Theorem 1.2.** *Weakening: the constants may depend on $\gamma$.*

   *Printed.* For $\Omega = B_{5/\mu}$, $\mathcal{D}_1$ and $\mathcal{D}_2$ balls of radius $1/\mu$ centred at $(0', \pm(1/\mu+\varepsilon/2))$, $\varphi = x_1$ and $\varepsilon \in (0, 1/(4\mu))$, "there exist positive constants $c$ and $C$, depending only on $n$, $k_1$, $k_2$, and $\mu$" such that (1.14) holds when $\gamma = 1/\mu$ and (1.15) holds when $\gamma \gt 1/\mu$.

   *Choice.* The constants $c$ and $C$ are chosen after $n$, $\mu$, $k_1$, $k_2$ and $\gamma$. The printed proof does not give constants uniform in $\gamma$: it uses the radius $r_0 = \min(1/2, (c_n/(2C_2))^{1/\min(\alpha,\beta)})$ and a threshold $\varepsilon_0$ "depending only on $n$ and $\gamma$" (p. 41). The printed claim is not known to be false. Both lower bounds hold for every $\varepsilon \in (0, 1/(4\mu))$; the printed proof treats $0 \lt \varepsilon \lt \varepsilon_0$, and the formal proof also covers the remaining range. The region $\Omega_{c\sqrt{\varepsilon}}$ is the part of $\widetilde\Omega$ between the two spheres with $|x'| \lt c\sqrt{\varepsilon}$, and the $L^\infty$ norm is the supremum there of the gradient of the $C^1$ representative of $u_+$. The standing assumption $\mathrm{dist}(\mathcal{D}_1\cup\mathcal{D}_2,\partial\Omega) \gt 1$ of p. 2 is not imposed. For the printed configuration this distance is $3/\mu - \varepsilon/2$, which is less than 1 when $\mu \ge 3$.

   *Effect.* The formal statement is weaker than the printed one in its constants and covers all $\mu \gt 0$. See `PaperFormalization.Section7.main_thm` in [Section7Optimality.lean](../PaperFormalization/Frozen/Section7Optimality.lean).

10. **p. 26, Lemma 5.5.** *Weakening of the symmetric clause for $n = 2$.*

    *Printed.* "there exist some $\beta \in (0,\sigma] \subset (0,1)$ and a universal positive constant $C$ depending also on $\gamma$" such that (5.21) and (5.22) hold. "Moreover, if the domain $\widetilde\Omega$ is symmetric in $x_j$ and the solution $u$ is odd in $x_j$ for some $1 \le j \le n-1$, then the constant $C$ depends on $\gamma$ only through $\gamma_0$."

    *Choice.* In the general clause, $\beta$ and $C$ are chosen after $\gamma$, as printed. In the symmetric clause for $n \ge 3$, $C$ is chosen before $\gamma$, so it depends on $\gamma$ only through $\gamma_0$, while $\beta$ may depend on $\gamma$. In the symmetric clause for $n = 2$, for every $\Gamma \ge \gamma_0$ there are $\beta \in (0, \sigma]$ and $C$, depending on $\gamma_0$ and $\Gamma$, such that (5.21) and (5.22) hold for all $\gamma \in [\gamma_0, \Gamma]$. The reason is that the printed proof takes $\beta = \min(\alpha_0, \sigma)$ (p. 27). For $n = 2$, $\alpha_0 = \alpha$ is of order $1/(\mu\gamma)$, so $\beta \to 0$ as $\gamma \to \infty$. The last step, the $C^{1,\beta}$ estimate for the Neumann problem that gives (5.22) (p. 29), would then be needed with explicit control of its constant as $\beta \to 0$, which the paper does not provide. The printed claim is not known to be false.

    *Effect.* For $n = 2$ the statement of Remark 1.3 about $\gamma \to \infty$ is not established by the printed argument; no formal statement uses it, because Theorems 1.1, 1.4 and 1.5 choose their constants after $\gamma$. See `PaperFormalization.Section5.section5_uniform_holder` in [Section5UniformHolder.lean](../PaperFormalization/Frozen/Section5UniformHolder.lean).

11. **p. 30, Lemma 5.6.** *Reformulation in the normalization $\mu = 1$.*

    *Printed.* "Let $h_1,h_2$ satisfy (1.4), (1.6), (1.8), (1.9), $u$ be the restriction to $\Omega_{R_0}$ of the global solution of (1.3)". The bounds in the conclusion distinguish $\gamma \ne 1$ from $\gamma = 1$, with $C$ "depending only on $n$, $k_0$, $\gamma$, $\lVert h_1\rVert_{C^{2,\sigma}}$, $\lVert h_2\rVert_{C^{2,\sigma}}$, and $\lVert\varphi\rVert_{L^\infty}$". Section 5 assumes "Without loss of generality, we may assume $\mu = 1$" (p. 21).

    *Choice.* The lemma is stated with $\mu = 1$ in (1.8)–(1.9), the normalization of Section 5. The exponent $\beta$ (from Lemma 5.5) is chosen after $\gamma$, and $C$ after $\beta$ and the value of $\lVert\varphi\rVert_{L^\infty(\partial\Omega)}$. The general constants of Deviation 8 apply. Lemma 5.5 and the main theorems keep a general $\mu \gt 0$. A companion statement for general $\mu$, with the case distinction $\mu\gamma \ne 1$ or $\mu\gamma = 1$, is also proved: `PaperFormalization.Section5.section5_physical_reduction` in [Section5PhysicalReduction.lean](../PaperFormalization/Frozen/Section5PhysicalReduction.lean).

    *Effect.* As stated. See `PaperFormalization.Section5.section5_normalized_reduction` in [Section5NormalizedReduction.lean](../PaperFormalization/Frozen/Section5NormalizedReduction.lean).

12. **pp. 43–45, Theorems 8.1 and 8.2: variable bonding parameters.** *Interpretation and constant dependence.*

    *Printed.* $\gamma_i \in C^{1,1}(\partial\mathcal{D}_i)$ with $\gamma_i \ge \gamma_0 \gt 0$ (8.1), and $\bar\gamma$ is the harmonic mean (8.3) of $\gamma_1(0', \varepsilon/2)$ and $\gamma_2(0', -\varepsilon/2)$. Theorem 8.1: "estimates (1.11)–(1.13) remain valid with $\gamma$ replaced by $\bar\gamma$". Theorem 8.2: "there exists a positive universal constant $C$ depending on $\bar\gamma$".

    *Choice.* The bonding parameters are given by fixed reference functions $g_1$, $g_2$, which are $C^{1,1}$ on a neighbourhood of the boundaries of the reference shapes (Deviation 1) and at least $\gamma_0$ there. They are carried rigidly with the inclusions: on $\partial\mathcal{D}_i$, $\gamma_i$ is $g_i$ composed with the translation by $\mp(\varepsilon/2)$ along the normal. So $\bar\gamma = 2/(g_1(0)^{-1} + g_2(0)^{-1})$, evaluated at the contact point of the reference shapes, does not change with $\varepsilon$. The constant $C$ is chosen after $g_1$ and $g_2$ and may depend on them, in particular on $\gamma_0$, $\bar\gamma$ and their $C^{1,1}$ norms, and not on $\bar\gamma$ alone. The printed sketches use derivatives of $\gamma_i$: the bound for the extra term (8.4) involves $\lVert\nabla\gamma_i\rVert_{L^\infty}$, and the closing remark on p. 45 says that the $C^{1,1}$ regularity of the bonding parameters is used. A constant depending on $\bar\gamma$ alone is therefore not obtained by the argument. The other constants are as in Deviation 8. In Theorem 8.1 the evenness of $\gamma_i$ in $x_j$ is required on $\partial\mathcal{D}_i$. Theorem 8.2 is for $n \ge 3$, as printed, and it carries the extra hypothesis $R_0 \le 1$ of Erratum 5.

    *Effect.* As stated. See `PaperFormalization.Section8.thm_variable_symmetric` in [Section8VariableSymmetric.lean](../PaperFormalization/Frozen/Section8VariableSymmetric.lean), `PaperFormalization.Section8.thm_variable_general` in [Section8VariableGeneral.lean](../PaperFormalization/Frozen/Section8VariableGeneral.lean), and the definition of a solution of (8.2), `PaperFormalization.Section8.is_robin_variable_solution` in [Section8RobinVariable.lean](../PaperFormalization/Frozen/Section8RobinVariable.lean).

## How the formal proof route differs

### External inputs

The formal proofs rely on seven published results that are not proved in Lean. Each is a Lean `axiom` in its own module, stated as a specialization of the cited result in the reading described below. No other axiom beyond `propext`, `Classical.choice` and `Quot.sound` is used.

| Short name | Lean axiom | Source | What it states |
|---|---|---|---|
| Dong–Li | [`External.dongli_thm26_identity`](../PaperFormalization/External/dongli_thm26_identity.lean) | H. Dong and Z. Li, J. Funct. Anal. 281 (2021), no. 9, 109167, Theorem 2.6 (= [14, Theorem 2.6]) | Unique solvability and the $W^{1,p}$ estimate for the conormal problem for the Laplacian in bounded connected domains satisfying the paper's Lipschitz condition and its Assumption 2.1, for $d \ge 2$ and $p \gt d/(d-1)$. |
| Evans | [`External.evans_morrey`](../PaperFormalization/External/evans_morrey.lean) | L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, Section 5.6.2, Theorem 5 | Morrey's inequality on bounded $C^1$ domains: for $p \gt n$, a $W^{1,p}$ function has a Hölder continuous representative, with a norm bound. |
| GT 8.36 | [`External.GT836Variable`](../PaperFormalization/External/GT836Variable.lean) | D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001, Corollary 8.36 | $C^{1,\alpha}$ estimate up to a (possibly empty) $C^{1,\alpha}$ boundary portion on which the solution vanishes, for divergence-form equations with $C^{\alpha}$ principal coefficients and divergence data, with zero lower-order coefficients, in a bounded domain of dimension at least 2. |
| GT 8.22 | [`External.GT822Holder`](../PaperFormalization/External/GT822Holder.lean) | Gilbarg–Trudinger, Theorem 8.22 with estimate (8.65) | Interior Hölder continuity of weak solutions of divergence-form equations, with the oscillation estimate. |
| GT 8.11 | [`External.GT811Smooth`](../PaperFormalization/External/GT811Smooth.lean) | Gilbarg–Trudinger, Corollary 8.11 | Interior smoothness of weak solutions of equations with smooth coefficients and data. |
| Dong | [`External.Dong27Laminate`](../PaperFormalization/External/Dong27Laminate.lean) | H. Dong, arXiv:1201.5146v1 (published as [10]), Corollary 2.7 | Interior estimates for scalar divergence-form equations whose coefficients and data are Hölder continuous in the horizontal directions only (laminates): bounds for the gradient, the Hölder seminorm of its horizontal part and of the normal flux. |
| DYZ | [`External.DYZ62Decay`](../PaperFormalization/External/DYZ62Decay.lean) | H. Dong, Z. Yang and H. Zhu, J. Reine Angew. Math. 830 (2026), 101–139 (= [19]); statement checked against arXiv:2409.05652v2, Lemma 6.2 | Decay of the averaged oscillation over spheres for solutions of the homogeneous reduced equation (5.8); this is Lemma 5.2 of the paper. |

Some inputs are stated in a particular reading, and in one case the reading differs from the literal wording of the source. In Dong–Li, Assumption 2.1(b) is used in a chart in which the boundary point is $(0, x_d)$ with $-Mr \lt x_d \le 0$, rather than the origin, and its condition on the downward cylinder is required only on the band $B'_r \times (-2Mr, -Mr)$; both choices differ from the literal text, and the axiom is the theorem under these hypotheses. One pair of constants serves the Lipschitz condition (their Definition 2.5) and Assumption 2.1, and the space $W^{1/p}_{p'}(\partial\Omega)$ carries the Gagliardo–Slobodeckij norm. In Dong, the constant, which the source lets depend on the Hölder seminorms of the coefficients in the horizontal directions, is chosen after upper bounds for these seminorms, so it is uniform over all coefficients that satisfy the bounds. In Evans, the phrase "relabeling and reorienting the coordinate axes" in the definition of a $C^1$ boundary (Appendix C.1) is read as an arbitrary orthogonal change of coordinates. In GT 8.36, the domain is assumed bounded, as in the setting of Sections 8.10–8.11 of Gilbarg–Trudinger, and the dimension is at least 2, as throughout that book.

### Which results use which inputs

All declarations are in the namespace `PaperFormalization`.

| Result | Lean declaration | External inputs used |
|---|---|---|
| Theorem 1.1 | [`Section5.thm_upperbound`](../PaperFormalization/Frozen/Section5UpperBound.lean) | all seven |
| Theorem 1.2 | [`Section7.main_thm`](../PaperFormalization/Frozen/Section7Optimality.lean) | all seven |
| Theorem 1.4 | [`Section6.thm_upperbound_3`](../PaperFormalization/Frozen/Section6UpperBound.lean) | all seven |
| Theorem 1.5 | [`Section5.thm_upperbound_2`](../PaperFormalization/Frozen/Section5UpperBound2.lean) | all seven |
| Lemma 2.1 | [`Section2.maximum_principle`](../PaperFormalization/Frozen/Section2MaximumPrinciple.lean) | none |
| Lemma 2.2 | [`Section2.variational_equivalence_and_unique_solvability`](../PaperFormalization/Frozen/Section2VariationalEquivalence.lean) | none |
| Lemma 2.3 | [`Section2.preliminary_regularity`](../PaperFormalization/Frozen/Section2PreliminaryRegularity.lean) | Dong–Li, Evans, GT 8.36 |
| Theorem 3.1 | [`Section3.section3_local_estimates`](../PaperFormalization/Frozen/Section3LocalEstimates.lean) | Dong |
| Lemma 4.1 | [`Section4.dimensional_reduction`](../PaperFormalization/Frozen/Section4DimensionalReduction.lean) | none |
| Proposition 5.1 | [`Section5.section5_reduced_decay_gap_controlled`](../PaperFormalization/Frozen/Section5ReducedDecay.lean) | DYZ, GT 8.11, GT 8.22 |
| Lemma 5.2 | [`Section5.section5_homogeneous_decay`](../PaperFormalization/Frozen/Section5HomogeneousDecay.lean) | DYZ, GT 8.11 |
| Lemma 5.3 | [`Section5.section5_inhomogeneous_nonnegative_s`](../PaperFormalization/Frozen/Section5InhomogeneousBound.lean) | none |
| Lemma 5.4 | [`Section5.section5_zero_mode`](../PaperFormalization/Frozen/Section5ZeroModeDecay.lean) | GT 8.11 |
| Lemma 5.5 | [`Section5.section5_uniform_holder`](../PaperFormalization/Frozen/Section5UniformHolder.lean) | all seven |
| Lemma 5.6 | [`Section5.section5_normalized_reduction`](../PaperFormalization/Frozen/Section5NormalizedReduction.lean) | all seven |
| Lemma 6.1 | [`Section6.section6_zero_mode_2d`](../PaperFormalization/Frozen/Section6ZeroModeDecay.lean) | none |
| Proposition 6.2 | [`Section6.section6_reduced_decay_2d_gap_controlled`](../PaperFormalization/Frozen/Section6ReducedDecay.lean) | none |
| Lemma 7.1 | [`exists_unique_radial_ode_solution_with_bounds`](../PaperFormalization/Frozen/RadialODE.lean) | none |
| Lemma 7.2 | [`radial_ode_solution_lower_barrier_and_two_sided_bounds`](../PaperFormalization/Frozen/RadialODEBounds.lean) | none |
| Lemma 7.3 | [`Section7.linear_lower`](../PaperFormalization/Frozen/Section7LinearComparison.lean) | none |
| Theorem 8.1 | [`Section8.thm_variable_symmetric`](../PaperFormalization/Frozen/Section8VariableSymmetric.lean) | all seven |
| Theorem 8.2 | [`Section8.thm_variable_general`](../PaperFormalization/Frozen/Section8VariableGeneral.lean) | all seven |

### Other differences in the proofs

- **Results quoted from [19].** Lemma 5.2 is [19, Lemma 6.2]. Its Lean statement is the input DYZ together with GT 8.11, which gives the smooth representative. Lemma 5.3, which is [19, Lemma 6.3], is proved in Lean in its corrected form (Erratum 2). Lemma 7.1, which is [19, Lemma 7.1], is proved in Lean. Neither uses an external input.
- **Lemma 2.3.** The paper cites [14, Theorem 2.6] and Morrey's inequality (p. 11); the inputs Dong–Li and Evans state these results. For the $C^{1,\beta}$ estimate for the Neumann problem, the paper cites [32, Theorem 1.2] (pp. 12 and 29). The formalization does not use [32]. It derives the needed $C^{1,\beta}$ estimates from GT 8.36, after a flattening of the boundary and an even reflection carried out in Lean.
- **Theorem 3.1.** The paper cites [10, Theorem 2 and Remark 3] (p. 16). The formalization uses Corollary 2.7 of the arXiv version of [10], the elliptic scalar case (input Dong).
- **Interior regularity.** Sections 5–8 use, without comment, smooth or Hölder continuous representatives of weak solutions. In the formalization these come from GT 8.11 and GT 8.22.
- **Companion statements.** Three further statements are proved and used. `PaperFormalization.Section2.preliminary_inclusion_holder` in [Section2InclusionHolder.lean](../PaperFormalization/Frozen/Section2InclusionHolder.lean) is (2.5) with $\lVert\varphi\rVert_{L^\infty(\partial\Omega)}$ on the right, uniform over rigid placements of the inclusions. `PaperFormalization.Section2.preliminary_local_regularity` in [Section2LocalRegularity.lean](../PaperFormalization/Frozen/Section2LocalRegularity.lean) is a version of (2.6) in a neighbourhood of the inclusions outside $\Omega_{R_0/8}$, with $\lVert\varphi\rVert_{L^\infty(\partial\Omega)}$ on the right. `PaperFormalization.Section5.section5_physical_reduction` in [Section5PhysicalReduction.lean](../PaperFormalization/Frozen/Section5PhysicalReduction.lean) is Lemma 5.6 for general $\mu$.

### Gaps in printed proofs supplied or bypassed by the formalization

Each item below concerns a printed proof, not a printed statement. Each result involved is proved in Lean without relying on the step as printed.

1. **p. 27, proof of Lemma 5.5.** After normalizing $\lVert\varphi\rVert_{L^\infty(\partial\Omega)} = 1$, the proof bounds $\partial_n u$ in $\Omega_{R_0}$ "by the harmonicity of $\partial_n u$, the estimate (2.6), and the maximum principle". The right side of (2.6) is $\lVert\varphi\rVert_{C^{1,\beta}(\partial\Omega)}$, so the resulting constant would depend on that norm. The formalization proves the local estimate `preliminary_local_regularity` with $\lVert\varphi\rVert_{L^\infty(\partial\Omega)}$ on the right (see above). Lemma 5.5 and the main theorems are stated and proved with $\lVert\varphi\rVert_{L^\infty(\partial\Omega)}$.
2. **p. 27, proof of Lemma 5.5, (5.26).** The bound $|\nabla u(x)| \le C(\varepsilon+|x'|^2)^{-1/2}$ is derived "By (3.2)". The right side of (3.2) contains $r\lVert\partial_{x_n}u\rVert_{L^\infty(\Omega_{x_0,2r})}$, which is bounded only afterwards with the help of (5.26); estimate (3.1) appears to be the intended reference. Moreover, (5.26) is asserted on all of $\Omega_{R_0}$, whereas Theorem 3.1 concerns centres in $\Omega_{R_0/2}$.
3. **p. 37, proof of Lemma 7.2.** The lower constant in (7.6) comes from $\hat h(4) \ge 2^{2\alpha-1}(2^\alpha-1)$. For $n = 2$ this tends to 0 as $\gamma \to \infty$, because then $\alpha \to 0$. So the printed argument does not give a constant $C_1$ depending only on $n$ in that case. The Lean statement keeps $C_1$ depending only on $n$, and the formal proof uses a different argument.
4. **pp. 41 and 43, proof of Theorem 1.2.** The constants depend on $\gamma$, through $r_0$ and through $\varepsilon_0$ ("depending only on $n$ and $\gamma$", resp. "on $n$, $\gamma$, $k_1$, $k_2$"), and the lower bounds are derived for $0 \lt \varepsilon \lt \varepsilon_0$ only. The Lean statement lets the constants depend on $\gamma$ (Deviation 9) and covers every $\varepsilon \in (0, 1/(4\mu))$.
5. **p. 35 (Section 6) and pp. 44–45 (Section 8).** Theorem 1.4 and Theorems 8.1–8.2 are proved in the paper by outlines: "We leave the details to the interested reader" (p. 35), and "we point out only the necessary modifications and give a brief proof sketch" (p. 44). The formal proofs are complete. In particular, the formal proof of Theorem 8.2 uses an explicit linear corrector in the reduced equation to treat the first-order part of the extra term (8.4).

## Outside scope

- **Remark 1.3 (pp. 7–8).** The finer dependence of the constants on $\gamma$ (through $\gamma_0$ and positive lower bounds of $1-\gamma\mu$ or $\gamma\mu-1$, with no dependence on an upper bound of $\gamma$ in (1.13)) and the comparison with [13] as $\gamma \to \infty$ are not formalized. The formal Theorems 1.1, 1.4 and 1.5 choose their constants after $\gamma$. For $n = 2$ the formal Lemma 5.5 does not establish the limit $\gamma \to \infty$ (Deviation 10).
- **Section 8 (p. 43).** The statement that existence, uniqueness and the maximum principle of Section 2 "still hold with minor modifications" for (8.2) is not formalized. Theorems 8.1 and 8.2 assume that a solution of (8.2) is given.
- **Section 8 (pp. 44–45).** The remark that the optimality of the estimates of Theorem 8.1 follows from Theorem 1.2 is not formalized. Neither is Case 2, "nearly constant" bonding parameters, under which the conclusions of Theorems 1.4 and 1.5 are said to remain valid with $\gamma$ replaced by $\bar\gamma$.
- **Remark 1.6 of v2 (perfectly conducting inclusions).** The statement that Theorems 1.4 and 1.5 also hold for perfectly conducting inclusions with LC-type imperfect interfaces is not formalized.
- **Appendix A.** The normal-preserving flattening map is not stated as a separate result.
- **Lemma 2.3.** The equivalence of the extension norm with a norm defined through boundary charts is not formalized (Deviation 4).
- **Introduction.** The background (the perfectly bonded problem, the literature and the physical motivation) and the open questions after Theorem 1.5 contain no claims to formalize.

## References used only as references

The following sources are relied on only through the external inputs above. Their results are trusted, not proved, and are stated in the versions listed.

- H. Dong and Z. Li, *The conormal and Robin boundary value problems in nonsmooth domains satisfying a measure condition*, J. Funct. Anal. 281 (2021), no. 9, Paper No. 109167 (journal version), Theorem 2.6.
- L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19, American Mathematical Society, 2010, Section 5.6.2, Theorem 5.
- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Classics in Mathematics, Springer, 2001: Corollary 8.11 (p. 186), Theorem 8.22 (p. 200) and Corollary 8.36 (p. 212).
- H. Dong, *Gradient estimates for parabolic and elliptic systems from linear laminates*, arXiv:1201.5146v1; published in Arch. Ration. Mech. Anal. 205 (2012), 119–149. Corollary 2.7.
- H. Dong, Z. Yang and H. Zhu, *Gradient estimates for the conductivity problem with imperfect bonding interfaces*, J. Reine Angew. Math. 830 (2026), 101–139; the statement used was checked against arXiv:2409.05652v2, Lemma 6.2.

The paper also cites G. M. Lieberman, Ann. Mat. Pura Appl. (4) 148 (1987), 77–99, Theorem 1.2, for the $C^{1,\beta}$ estimate for the Neumann problem. The formalization does not use this source.
