# MatrixConcentration

[![Lean Action CI](https://github.com/vltanh/lean4-matrix-concentration/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/vltanh/lean4-matrix-concentration/actions/workflows/lean_action_ci.yml)

A Lean 4 library of bounds for the eigenvalues of random matrices, on Mathlib alone:

- Lieb's theorem: `A ↦ tr exp (H + log A)` is concave on the positive definite matrices;
- the matrix Laplace transform method, with the master bounds for a sum of independent random
  Hermitian matrices;
- the matrix Bernstein inequality, for the tail and for the expectation of the largest eigenvalue;
- the bound of Feige and Ofek for the spectral norm of the adjacency matrix of a sparse random graph
  with independent edges of any probabilities at most `d/n`.

The first three follow J. A. Tropp's *An Introduction to Matrix Concentration Inequalities* (2015),
the last one P. Chin, A. Rao and V. Vu (2015). Full references are in
[docs/REFERENCES.md](docs/REFERENCES.md).

**Status.** Every result below is proved. The library has no `sorry` and no axiom beyond Lean's
standard [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound); [`scripts/Audit.lean`](scripts/Audit.lean) checks this for every
declaration.

**Not formalized.** The Bernstein inequality for rectangular matrices (Tropp, Theorem 6.1.1); the
matrix Chernoff inequality, matrix Gaussian and Rademacher series, and the bounds with the intrinsic
dimension (Tropp, Chapters 4, 5 and 7); the spectral norm of the whole random graph when `d` is at
least a multiple of `log n` (Chin, Rao and Vu, Lemma A.1).

## Results

Matrices are complex, square and indexed by a finite type, of dimension `d`, unless said otherwise.
Functions of a Hermitian matrix are given by Mathlib's continuous functional calculus `cfc`, `‖·‖`
is the spectral norm, [`lambdaMax`](MatrixConcentration/Defs.lean#L31) and [`lambdaMin`](MatrixConcentration/Defs.lean#L37) are the extreme eigenvalues, and `expect μ X` is
the expectation of a random matrix, entry by entry. Numbers in the tables are those of the arXiv
versions.

### Lieb's theorem

| Theorem | Lean | Tropp 2015 |
| --- | --- | --- |
| for `H` Hermitian, `A ↦ tr exp (H + log A)` is concave on the positive definite matrices | [`lieb`](MatrixConcentration/Lieb/Theorem.lean#L48) | Theorem 8.1.1 |
| `tr exp (H + log A) = max { tr (T H) + tr A − D(T; A) : T positive definite }` | [`isGreatest_trace_exp_add_log`](MatrixConcentration/Lieb/Theorem.lean#L34) | (8.1.2) |
| the relative entropy `D(A; H) = tr (A (log A − log H) − (A − H))` is nonnegative and jointly convex | [`relativeEntropy_nonneg`](MatrixConcentration/Lieb/RelativeEntropy.lean#L59), [`convexOn_relativeEntropy`](MatrixConcentration/Lieb/RelativeEntropy.lean#L73) | Proposition 8.1.3, Theorem 8.1.4 |
| Klein's inequality, and its generalized form | [`klein`](MatrixConcentration/Lieb/TraceInequalities.lean#L69), [`generalized_klein`](MatrixConcentration/Lieb/TraceInequalities.lean#L37) | Section 8.3.5, Proposition 8.3.5 |
| `log A` is the integral of `(1 + u)⁻¹ I − (A + u I)⁻¹` over `u > 0` | [`cfc_log_eq_integral`](MatrixConcentration/Lieb/LogIntegral.lean#L109) | Proposition 8.4.1 |
| the logarithm is operator monotone and operator concave | [`cfc_log_le_cfc_log`](MatrixConcentration/Lieb/Logarithm.lean#L39), [`log_operator_concave`](MatrixConcentration/Lieb/Logarithm.lean#L58) | Propositions 8.4.4, 8.4.8 |
| the operator Jensen inequality | [`OperatorConvexOn.jensen`](MatrixConcentration/Lieb/OperatorJensen.lean#L129) | Theorem 8.5.2 |
| the perspective of an operator convex function is operator convex | [`OperatorConvexOn.matrixPerspective_le`](MatrixConcentration/Lieb/Perspective.lean#L83) | Theorem 8.6.2 |

### The matrix Laplace transform method

For a random Hermitian matrix `Y`, and for independent random Hermitian matrices `X k` with
integrable exponentials, `θ` is any number of the sign given. Tropp takes the infimum or the
supremum over `θ`.

| Theorem | Lean | Tropp 2015 |
| --- | --- | --- |
| `P(λ_max(Y) ≥ t) ≤ e^(−θt) E tr e^(θY)` for `θ > 0`; `P(λ_min(Y) ≤ t) ≤ e^(−θt) E tr e^(θY)` for `θ < 0` | [`measureReal_le_lambdaMax_le`](MatrixConcentration/Laplace/Eigenvalues.lean#L61), [`measureReal_lambdaMin_le_le`](MatrixConcentration/Laplace/Eigenvalues.lean#L73) | Proposition 3.2.1 |
| `E λ_max(Y) ≤ θ⁻¹ log E tr e^(θY)` for `θ > 0`; `E λ_min(Y) ≥ θ⁻¹ log E tr e^(θY)` for `θ < 0` | [`integral_lambdaMax_le`](MatrixConcentration/Laplace/Eigenvalues.lean#L117), [`le_integral_lambdaMin`](MatrixConcentration/Laplace/Eigenvalues.lean#L127) | Proposition 3.2.2 |
| `E tr exp (H + X) ≤ tr exp (H + log E e^X)` for `H` Hermitian | [`integral_trace_exp_add_le`](MatrixConcentration/Laplace/Cgf.lean#L100) | Corollary 3.4.2 |
| `E tr exp (∑ θ X k) ≤ tr exp (∑ log E e^(θ X k))` | [`integral_trace_exp_smul_sum_le`](MatrixConcentration/Laplace/Master.lean#L66) | Lemma 3.5.1 |
| `P(λ_max(∑ X k) ≥ t) ≤ e^(−θt) tr exp (∑ log E e^(θ X k))` for `θ > 0`; the same for `P(λ_min(∑ X k) ≤ t)` and `θ < 0` | [`measureReal_le_lambdaMax_sum_le`](MatrixConcentration/Laplace/Master.lean#L90), [`measureReal_lambdaMin_sum_le_le`](MatrixConcentration/Laplace/Master.lean#L106) | Theorem 3.6.1, (3.6.3), (3.6.4) |
| `E λ_max(∑ X k) ≤ θ⁻¹ log tr exp (∑ log E e^(θ X k))` for `θ > 0`; the reverse inequality for `E λ_min(∑ X k)` and `θ < 0` | [`integral_lambdaMax_sum_le`](MatrixConcentration/Laplace/Master.lean#L143), [`le_integral_lambdaMin_sum`](MatrixConcentration/Laplace/Master.lean#L160) | Theorem 3.6.1, (3.6.1), (3.6.2) |

### The matrix Bernstein inequality

Let `X k` be independent random Hermitian matrices of dimension `d ≥ 1`, with `E X k = 0`,
`λ_max(X k) ≤ L` almost surely, and integrable entries of `X k` and `(X k)²`. Let
`v = ‖∑ E (X k)²‖`.

| Theorem | Lean | Tropp 2015 |
| --- | --- | --- |
| `P(λ_max(∑ X k) ≥ t) ≤ d exp (−(t²/2) / (v + L t/3))` for `t ≥ 0` | [`bernstein_tail`](MatrixConcentration/Bernstein/Hermitian.lean#L46) | Theorem 6.6.1, (6.6.3) |
| `E λ_max(∑ X k) ≤ √(2 v log d) + (L/3) log d` | [`bernstein_integral`](MatrixConcentration/Bernstein/Hermitian.lean#L114) | Theorem 6.6.1, (6.6.2) |
| the tail bound for real symmetric matrices | [`bernstein_tail_real`](MatrixConcentration/Bernstein/Hermitian.lean#L149) | corollary |
| `log E e^(θX) ≤ ((θ²/2) / (1 − θL/3)) E X²` for `0 < θ < 3/L` | [`cfc_log_expect_cfc_exp_smul_le`](MatrixConcentration/Bernstein/Cgf.lean#L160) | Lemma 6.6.2 |

### Sparse random graphs

`A` is the adjacency matrix of a random graph on `n` vertices with independent edges, each of
probability at most `d/n`, and `M_S` is `M` with the rows and columns outside `S` replaced by zero.

[`feigeOfek`](MatrixConcentration/FeigeOfek/Theorem.lean#L163): for all `r, K > 0` there is a constant `C` such that, for every `n ≥ 2` and `d > 0`,
with probability at least `1 − n^(−r)`, every set `S` of vertices whose degrees inside `S` are at
most `K d` satisfies `‖(A − E A)_S‖ ≤ C √d`.

With `d = σ² n`, `K = 20` and the vertices of degree at most `20 σ² n` for `S`, this is Lemma 3.3 of
Chin, Rao and Vu, where the probability is `1 − o(1)`. That form is [`feigeOfek_trimmed`](palomar/SparseRandomGraphs/Challenge.lean#L114), in the
Palomar entry.

| Step | Lean | Chin, Rao and Vu 2015 |
| --- | --- | --- |
| the light couples `(u, v)`, with `\|x_u y_v\| ≤ √d/n` | [`measureReal_lightSum_gt_le`](MatrixConcentration/FeigeOfek/Light.lean#L232) | proof of Lemma A.1 |
| the discrepancy property of the edge counts | [`measureReal_not_discrepancy_le`](MatrixConcentration/FeigeOfek/Discrepancy.lean#L319) | Lemma A.3 |
| the heavy couples of a graph with that property | [`heavySum_le`](MatrixConcentration/FeigeOfek/Heavy.lean#L237) | Lemma A.2, Appendix D |

## Method

**Lieb's theorem** is proved as in Tropp's Chapter 8. The trace exponential is a partial maximum of
an affine function minus the relative entropy, so its concavity follows from the joint convexity of
the relative entropy. The relative entropy is a positive linear functional of the matrix perspective
of `a − 1 − log a` at a pair of commuting Kronecker products, and the perspective is operator convex
by the operator Jensen inequality. The operator convexity of `−log` comes from the integral
representation of the logarithm and the Schur complement.

**The Laplace transform method.** Lieb's theorem and Jensen's inequality bound one factor at a time
of the trace exponential of a sum, with Fubini's theorem; with Markov's inequality this gives the
master bounds. **Bernstein's inequality** bounds each cumulant generating function through the
increasing function `(e^x − 1 − x)/x²`, and chooses `θ`.

**Sparse random graphs.** The spectral norm is at most twice the largest value of `xᵀ (A − E A) y`
over a net of the unit ball. The light couples are bounded by an exponential moment and a union over
the net. The heavy couples are grouped into dyadic blocks, and the numbers of edges between blocks
are bounded by the degrees and by the discrepancy property.

Facts that the sources use without proof, proved here: the Courant–Fischer argument for the
monotonicity of the eigenvalues in the semidefinite order (Tropp cites the theorem); the size of the
net, and the Bernstein and Chernoff bounds for sums of independent indicators (Chin, Rao and Vu cite
them).

## Differences from the sources

Statements:

- Tropp assumes throughout that the expectations exist (Section 2.2.1). Here the integrability is a
  hypothesis; in Bernstein's inequality that of `(X k)²` too, since `X k` is bounded only above.
- In [`bernstein_integral`](MatrixConcentration/Bernstein/Hermitian.lean#L114), `0 ≤ L` is assumed for the empty sum. For at least one matrix it follows
  from the other hypotheses.
- [`feigeOfek`](MatrixConcentration/FeigeOfek/Theorem.lean#L163) has a rate for the probability and holds for all admissible sets at once.
- The degree bound of Lemma A.3 of Chin, Rao and Vu is not proved: bounded degrees are a condition
  on `S`.

Proofs:

- In the representation of the relative entropy by Kronecker products, `H` is transposed (see the
  errors below).
- In Corollary 3.4.2, Jensen's inequality is applied to `ε I + e^X` on the closed set of the
  matrices `A ≥ ε I`, and `ε → 0`: Mathlib's Jensen inequality needs a closed set.
- In Propositions 3.2.1 and 3.2.2, Markov's inequality is applied to the trace itself, and Jensen's
  inequality to the exponential instead of the logarithm.
- The formula (8.6.1) for the perspective of commuting matrices uses the functional calculus, not a
  simultaneous diagonalization.
- In [`bernstein_integral`](MatrixConcentration/Bernstein/Hermitian.lean#L114) the infimum over `θ` is computed with `θ = s / (1 + s L/3)`.
- [`bernstein_tail_real`](MatrixConcentration/Bernstein/Hermitian.lean#L149) is deduced from the complex case.
- The net for the random graph consists of points of a grid and is closed under replacing
  coordinates by zero, so one union bound serves all sets `S`. Chin, Rao and Vu take a `1/2`-net of
  the sphere and a union over the `2ⁿ` sets.
- The light couples are bounded by a direct exponential moment estimate; Chin, Rao and Vu cite a
  Bernstein inequality.

Arguments shorter than those of the sources are in
[docs/SHORTER_PROOFS.md](docs/SHORTER_PROOFS.md).

## Errors in the sources

None of them affects the theorems above. The docstrings give the details.

Tropp (arXiv:1501.01571v1):

- (8.7.4) and (8.7.5): the functional `φ(M) = ιᴴ M ι` of Section 8.7.6 satisfies
  `φ(A ⊗ H) = tr (A Hᵀ)`, not `tr (A H)`. For the Pauli matrix `σ_y`, `φ(σ_y ⊗ σ_y) = −2` and
  `tr (σ_y σ_y) = 2`. With `tr (A H)` the monotonicity (8.7.5) fails for complex Hermitian matrices:
  `I ⊗ I − σ_x ⊗ σ_x − σ_y ⊗ σ_y − σ_z ⊗ σ_z` is positive semidefinite, and its sum of traces is
  `−4`. The representation (8.8.1) needs `Hᵀ` in the place of `H`. ([`kroneckerForm_kronecker`](MatrixConcentration/Lieb/Kronecker.lean#L63),
  [`relativeEntropy_eq_kroneckerForm`](MatrixConcentration/Lieb/Kronecker.lean#L108))
- After (6.6.2), the denominator of the optimal `θ` is printed as `2L²t + 9(Y) + 6L√(2(Y) log d)`; it
  is `2L² log d + 9v(Y) + 6L√(2v(Y) log d)`.
- In the proof of (6.6.3), `θ = t / (v(Y) + L t/3)` is `3/L` when `v(Y) = 0`, outside the range
  `0 < θ < 3/L`. [`bernstein_tail`](MatrixConcentration/Bernstein/Hermitian.lean#L46) uses `3/(2L)` in that case.

Chin, Rao and Vu (arXiv:1501.05021v2):

- Lemma A.3 and (1.2) are printed with `|T|` for any two sets `S` and `T`. They need `|S| ≤ |T|`:
  for edges of probability `n^(−1/2)`, `T = {v}` and the neighbours of `v` for `S` are a
  counterexample. The property [`Discrepancy`](MatrixConcentration/FeigeOfek/Defs.lean#L149) has `max(|S|, |T|)`. Appendix D uses (1.2) with `|T|`
  for every pair of blocks; here the pairs with `|S| > |T|` are treated by exchanging `x` and `y`.
- The proof of Lemma A.3 applies Chernoff's bound to the number of edges `e(S, T)` as a sum of
  independent indicators. An edge with both ends in `S ∩ T` counts twice, which costs a factor `2`.
- Lemma A.2 has the constant `max(16, 8c₁, 32c₂, 32c₃)`, but its proof bounds the couples of each of
  six cases, so the constant is a sum: `2(24 + 8c₁ + 16c₂ + 64c₃)` in [`heavySum_le`](MatrixConcentration/FeigeOfek/Heavy.lean#L237). Case 4(b) also
  needs `c₂ ≥ e`.
- In the proof of Lemma A.1, the probability `1 − exp(−3n)` counts one vector of the net, where the
  union is over pairs. Their estimate gives `1 − 2 exp(−1.4n)`, and `1 − 2 exp(−0.7n)` after the union
  over the `2ⁿ` sets of vertices, which is printed as `1 − exp(−(3 − ln 2)n)`.

## Using the library

Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`, the module system. In a [`lakefile.toml`](lakefile.toml), with `<commit>`
replaced by the full hash of the commit to use:

```toml
[[require]]
name = "MatrixConcentration"
git = "https://github.com/vltanh/lean4-matrix-concentration"
rev = "<commit>"
```

Then `import MatrixConcentration`, or one of its modules, such as
[`MatrixConcentration.Bernstein.Hermitian`](MatrixConcentration/Bernstein/Hermitian.lean) or [`MatrixConcentration.FeigeOfek.Theorem`](MatrixConcentration/FeigeOfek/Theorem.lean). The declarations
are in the namespace [`MatrixConcentration`](MatrixConcentration).

| Directory | Contents |
| --- | --- |
| [`Defs.lean`](MatrixConcentration/Defs.lean) | the definitions of the main statements |
| [`Lieb/`](MatrixConcentration/Lieb) | the logarithm, operator convexity, the operator Jensen inequality, the perspective, the relative entropy, Lieb's theorem |
| [`Laplace/`](MatrixConcentration/Laplace) | extreme eigenvalues, the trace exponential, the bounds for one matrix and the master bounds |
| [`Bernstein/`](MatrixConcentration/Bernstein) | the bound for the cumulant generating function, the inequality for Hermitian and for real symmetric matrices |
| [`FeigeOfek/`](MatrixConcentration/FeigeOfek) | sparse random graphs: light couples, discrepancy, heavy couples, the theorem |
| [`ForMathlib/`](MatrixConcentration/ForMathlib) | general lemmas that Mathlib does not have |

Build with `lake build`; audit the axioms with `lake env lean scripts/Audit.lean`.

## Palomar

The main theorems are packaged as entries for the [Palomar registry](https://palomar-registry.org).
In an entry, `Challenge.lean` states the theorems with `sorry`, importing only Mathlib; `Solution.lean` proves the same statements from the library;
`comparator.json` configures Lean's Comparator, which checks that the two agree; and
`formalization.yaml` is the metadata.

| Entry | Theorems |
| --- | --- |
| [`palomar/MatrixBernstein`](palomar/MatrixBernstein) | Lieb's theorem, the master bounds, the matrix Bernstein inequality |
| [`palomar/SparseRandomGraphs`](palomar/SparseRandomGraphs) | the bound of Feige and Ofek, for all sets of bounded degree and for the graph without its vertices of high degree |

Check an entry with `lake env lake comparator --config=palomar/MatrixBernstein/comparator.json`. The
definitions in the Challenges are copies of marked blocks of [`MatrixConcentration/Defs.lean`](MatrixConcentration/Defs.lean), made by
[`scripts/sync_challenge_defs.py`](scripts/sync_challenge_defs.py).

## Literature

Lieb's theorem is Theorem 6 of Lieb (1973), who deduced it from another concavity theorem; Epstein
(1973) gave a proof by complex analysis. The proof followed here is that of Tropp (2012, *From joint
convexity of quantum relative entropy to a concavity theorem of Lieb*), with the joint convexity of
the relative entropy (Lindblad 1973) proved after Effros (2009). Ahlswede and Winter (2002) brought
the Laplace transform method to matrices, with the Golden–Thompson inequality; Oliveira
(arXiv:0911.0600) used that inequality more effectively; Tropp (2012, *User-friendly tail bounds*)
introduced the use of Lieb's theorem. This account follows the notes of Tropp's Chapters 3 and 8.

The method of light and heavy couples goes back to Friedman, Kahn and Szemerédi (1989), for random
regular graphs; Feige and Ofek (2005) applied it to sparse random graphs. The proof here follows
Chin, Rao and Vu; the two earlier papers were not consulted.

### Other formalizations

Searched on 21 December 2026: GitHub (code and repositories), the web, arXiv and the Palomar
registry. The projects are in Lean 4. They were read as text and not built, and no code of them is
used here, except for the port named at the end.

Lieb's theorem and the matrix Bernstein inequality have been formalized several times:

| Project | Contents |
| --- | --- |
| [BuxinSu/LearningTheoryFormalizations](https://github.com/BuxinSu/LearningTheoryFormalizations) | the whole of Tropp's monograph: Lieb's theorem by the same proof, the master bounds, the Chernoff, Bernstein (Hermitian and rectangular), Khintchine and intrinsic dimension bounds; it also notes the error in (8.7.4) |
| [NLA-lib/NLAlib](https://github.com/NLA-lib/NLAlib) | Lieb's theorem by the same proof, over `ℝ` and `ℂ`; the Laplace transform method; Bernstein for Hermitian and rectangular matrices, tail and expectation; the Chernoff, Freedman, Khintchine and intrinsic dimension bounds |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) (PaperLib) | Lieb's theorem; Bernstein for real symmetric and rectangular matrices, with one-sided bounds, intrinsic dimension, and sampling without replacement |
| [LionSR/QICLean](https://github.com/LionSR/QICLean) | Lieb's theorem; Bernstein's tail bound for Hermitian and rectangular matrices |
| [Lean-MoDS/StatsMLlib](https://github.com/Lean-MoDS/StatsMLlib) | Lieb's theorem; the two-sided tail bound for real symmetric matrices, after Vershynin's book |
| [dududuguo/HighDimProb](https://github.com/dududuguo/HighDimProb) | Lieb's theorem; the two-sided tail bound for real symmetric matrices |
| [cslib-community/cslib-frontier](https://github.com/cslib-community/cslib-frontier) | Lieb's theorem; the one-sided tail bound for Hermitian matrices bounded above, on finite probability spaces |
| [YuanheZ/lean-stat-learning-theory](https://github.com/YuanheZ/lean-stat-learning-theory) | Lieb's theorem; the two-sided tail bound for real symmetric matrices, after Vershynin's book |
| [allenhaozhu/NTK-Lean](https://github.com/allenhaozhu/NTK-Lean) | Lieb's theorem and the tail bound for Hermitian matrices, for [arXiv:2611.27487](https://arxiv.org/abs/2611.27487); only the paper was read |

Related trace inequalities are in
[eiKeViN/Lean-LiebConcavity](https://github.com/eiKeViN/Lean-LiebConcavity) (Lieb's concavity theorem
for `tr (K* A^s K B^(1−s))`, with the operator convexity of powers left as `sorry`),
[Hayata-Yamasaki-Group/lean-quantum](https://github.com/Hayata-Yamasaki-Group/lean-quantum) and
[leanprover-community/physlib](https://github.com/leanprover-community/physlib) (the Lieb–Ando trace
inequalities and data processing). Nothing on these results was found in Isabelle or Rocq.

For the bound of Feige and Ofek, [lean4-power-of-few](https://github.com/vltanh/lean4-power-of-few) has
it for the whole graph `G(n, p)` with `pn ≥ c log n`; the proof here was ported from it. The library of
[Formal Papers](https://github.com/google-deepmind/formal-papers) has it for the whole graph, for
independent entries with means at most `d/n` and `d ≥ c log n`
(`measureReal_spectralNorm_sub_expected_gt_le`). No entry of the Palomar registry on these results
was found.

## Credits

- Maintained by The-Anh Vu-Le.
- Written by Claude (Anthropic's Claude Opus 5.6, `claude-opus-5-6`) in Claude Code 2.1.354, with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, on 21 December 2026.
- The proof of the bound of Feige and Ofek was ported from
  [lean4-power-of-few](https://github.com/vltanh/lean4-power-of-few), by the same maintainer. The
  header of each adapted file names its source.
- An independent agent compared the statements and the proofs with the sources. No person has
  reviewed them; Lean has checked the proofs.

| Agent | Work | Time |
| --- | --- | --- |
| Lieb | Lieb's theorem | 10 min |
| Laplace and Bernstein | the Laplace transform method and the matrix Bernstein inequality | 13 min |
| Random graphs | the bound of Feige and Ofek | 8.5 min |
| Reviewer | comparison of the statements and the proofs with the sources | 7 min |
| Revision | the changes that the review asked for | 16 min |
| Documents | the documents and the Palomar entries | 28 min |

The main session coordinated them.

## Licence

Apache 2.0 ([`LICENSE`](LICENSE)).
