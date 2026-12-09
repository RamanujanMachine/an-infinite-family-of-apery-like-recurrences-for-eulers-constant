# An Infinite Family of Apéry-like Recurrences for Euler’s Constant

[arXiv](https://arxiv.org/abs/2610.13919)

Rotem Kalisch, Tali Monderer, Elyasheev Leibtag, Shachar Weinbaum, Michael Shalyt and Ido Kaminer

This package contains the notebook used to generate all examples in the examples section,
as well as some other examples that are not showcased in the paper.
The notebook is also hosted on [Google Colab](https://colab.research.google.com/drive/189rWd7_7M1i2d5E03OoMwGTWVuG1V75l#scrollTo=FJyoutk_qQj8).

The package also contains a Lean formalization of the Mellin–Barnes
asymptotics used in the paper.

## Notebook: constructions and numerical examples

[examples.ipynb](examples.ipynb) begins with a short `ramanujantools` tutorial:
matrix walks, conversion to linear recurrences using the cyclic vector method,
and numerical evaluation of limits, approximation errors, and delta values.

The examples then explore:

- The order-3 construction in the manuscript, from its conservative matrix
  field and trajectory to a recurrence giving approximations to γ + log(z)
  for positive rational z.
- A family of order-3 recurrences, including proven and conjectured convergent
  cases, compared numerically with the constructions of Aptekarev et al. and Rivoal.
- A symbolic check of the gauge transform, up to a scalar factor, between
  the dual `(0, 0; 1, 1, 1)` trajectory and Rivoal's recurrence at z = 1.
- Three trajectories that fail to approximate γ, with primal asymptotics
  and a comparison of their errors against a trajectory that converges to γ.
- Order-4 and order-5 examples in the proven family $\mathcal{T}_r$ at z = 1.

The notebook includes result tables and the code generating the convergence
comparison figures.

## Lean formalization

The sources in [lean/](lean/) prove this work's equal-slope Mellin–Barnes
asymptotics: growth estimates, complex linear independence, and strong
recessiveness of the vector-valued integral sequences for every rank `r ≥ 3`,
and Neuschel's supporting uniform Laplace theorem, Theorem 3.1 of
[*A uniform version of Laplace's method for contour integrals*](https://doi.org/10.1524/anly.2012.1147).

The lean formalization was generated using GPT-6.1-Sol which prompted to generate those given the preprint.

| Result | Entry point | Final theorem |
| --- | --- | --- |
| Asymptotic Extraction | [ThisWork.lean](lean/ThisWork.lean) | [`ThisWork.asymptotic_extraction`](lean/ThisWork/AsymptoticExtraction.lean) |
| Rank-three specialization | [RankThree.lean](lean/ThisWork/RankThree.lean) | [`ThisWork.lemma8`](lean/ThisWork/RankThree.lean) |
| Neuschel, Theorem 3.1 | [Neuschel.lean](lean/Neuschel.lean) | [`Neuschel.neuschel_theorem_3_1_published`](lean/Neuschel/PublishedTheorem.lean) |

The rank-three theorem is stated for every real `z > 0`. The integrals `RankThree.branchIntegral α₁ α₂ z`
include the full Mellin–Barnes factor `z^(n-x)`. Their common growth scale is
`H(n) z^n`, with limiting saddles `(α₁ α₂ z)^(1/3) ρⱼ` and an
`O(n^(1/3))` error in the exponent. Constants and thresholds may depend on `z`.
The theorem includes complex linear independence of the three integral sequences.
The specialization `ThisWork.lemma8_one` recovers the result at `z = 1`.

[`ThisWork.lemma8_with_strongRecessiveness`](lean/ThisWork/RankThree.lean)
also proves that branch three is strongly recessive relative to the span of
branches one and two: every nontrivial fixed complex combination of these two
branches is eventually nonzero, and the ratio of
branch three's vector norm to its norm decays faster than every inverse power
of `n`. [`ThisWork.RankThree.equal_stronglyRecessive`](lean/ThisWork/RankThree.lean)
extends this conclusion to all equal lower slopes `(b,b,b)`, `b ≥ 1`, with
symbolic `z > 0`.

The equal-slope Mellin–Barnes theorem covers every integer `r ≥ 3`, equal lower slope
`b ≥ 1`, positive real upper gaps `A₁,…,Aᵣ₋₁`, and real `z > 0`.
Writing `c = (z ∏ Aᵢ)^(1/r)`, its exponential term is
`−r c Re(ρ) n^(1−1/r)`, with error `O(n^(1−2/r))`, for each `r`th root
of unity `ρ`. The common scale is `z^(bn) ∏ Γ(Aᵢ n+1)`.
It proves independence of all `r` integral sequences and strong recessiveness
of the positive-real-saddle branch against every nontrivial fixed combination
of the other branches. Even ranks include the saddle on the negative real
axis, handled by a mesoscopic displacement of the Hankel banks before
applying the common local saddle expansion.

The common analytic intermediate lemma is
[`ThisWork.branch_saddle_asymptotics`](lean/ThisWork/SaddleAsymptotics.lean).
It provides the growth estimate and normalized saddle moments for **all**
branches, including the negative-real saddle in even rank. Its
`SaddleAsymptotics.normalized_moments` corollary divides by the actual zeroth
integral coordinate and gives the limiting column `(1, s, …, s^(r−1))`.
`zeroth_growth` also extracts the scalar zeroth-coordinate growth rate.
`normalized_recentered_moments` gives the moment limit for the original moments
with arbitrary equal lower slope `b`, after the exact moment recentering.
The main independence and quantitative recessiveness proofs consequently use
one Vandermonde argument, without an even-rank dominance case.

The kernel analysis uses the signed Gamma factor
`Γ(εx + (1−ε)/2)^(εr)`, with `ε = ±1`.
[SignedGammaKernel.lean](lean/ThisWork/SignedGammaKernel.lean),
[SignedSaddleEquation.lean](lean/ThisWork/SignedSaddleEquation.lean), and
[SignedKernelNorm.lean](lean/ThisWork/SignedKernelNorm.lean) share the product
calculus, saddle equation, uniform approximation, and Stirling decomposition.
The local chart choice changes the Gamma argument and its domain check.
Exact saddle construction and parameter compactification are also shared.

The shared implementation in [SaddleModel.lean](lean/ThisWork/SaddleModel.lean)
handles saddle indexing, Gaussian normalization, and passage from a local
expansion plus a negligible remainder to full moment limits.
[SaddleModelGrowth.lean](lean/ThisWork/SaddleModelGrowth.lean) controls the
inverse saddle normalizer. [SaddleAsymptotics.lean](lean/ThisWork/SaddleAsymptotics.lean)
transfers its growth directly to the zeroth integral coordinate, then derives
vector growth from the normalized moments. The contour arguments supply the
local identities, remainder estimates, and saddle-kernel estimates.

For the negative-real saddle, the Hankel banks are widened to heights
`±R^(1/4)`, where `R = n^(1−1/r)`. Both banks and the finite connector
are retained in the exact contour identity. A pointwise Gamma reflection
identity separates a smooth kernel from its periodic multiplier: the lower
multiplier tends uniformly to one, while the upper bank is suppressed.
The smooth kernel uses the same local Neuschel expansion as the other
branches. Sharp bounds near the saddle, a global phase gap, and explicit
connector estimates transfer all normalized moments to the original integral.
No finite Fourier identity or exponential-tilting argument is used.

The paper-facing definitions in [PaperBranches.lean](lean/ThisWork/PaperBranches.lean)
use the paper's exact Fourier labels: Lean index `k` represents `j = k + 1`,
with `ĵ = j` for `j ≤ r/2` and `ĵ = j − r` otherwise. Thus `I_r` is the
zero-label, positive-real-saddle branch. `paperKernel`, `paperBranchKernel`,
and `paperIntegral` use the upper coordinates `aᵢ` directly, with gaps `b − aᵢ`.
The integrals use the fixed Hankel representative from the contour-deformation
proofs, with moments `(1, bn−x, …, (bn−x)^(r−1))`.

[`ThisWork.asymptotic_extraction`](lean/ThisWork/AsymptoticExtraction.lean)
combines independence and the growth estimates with an explicit bound for every
fixed nonzero complex combination `S = ∑_{j<r} λⱼ Iⱼ`:
`‖I_r(n)‖ / ‖S(n)‖ ≤ exp(−Δ n^(1−1/r) + C_λ n^(1−2/r))` eventually,
where `Δ = r c (1 − cos(2π/r)) > 0`. It also proves that `S(n)` is eventually
nonzero. The original superpolynomial recessiveness statements follow from
this stronger bound.

The rank-three results are compatibility corollaries in `RankThree.lean`;
the arbitrary-rank proof is the primary development directly under `ThisWork`.

The trajectory corollary
[`ThisWork.TStar.mellinBarnes_asymptotics`](lean/ThisWork/Trajectories.lean)
explicitly assumes membership in $\mathcal{T}_r$, with signed integer upper coordinates
`aᵢ ≤ 0` and equal positive integer lower coordinates `b`.
It applies the analytic theorem with `Aᵢ = b − aᵢ`, proving growth,
independence, and strong recessiveness for those integral sequences.
[`ThisWork.TStar.asymptotic_extraction`](lean/ThisWork/Trajectories.lean)
gives the paper-indexed version with the explicit exponential separation rate.

With [elan](https://github.com/leanprover/elan) installed, verify the proofs with:

```bash
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

Lean and Mathlib are pinned to version 4.35.0; `lake-manifest.json` records the
dependency revisions. The audit checks every declaration in both libraries,
including the final theorems, and permits only Lean's standard `propext`,
`Classical.choice`, and `Quot.sound` axioms. No `sorry` or added axioms are used.
