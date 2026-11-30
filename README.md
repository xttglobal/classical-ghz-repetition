# A geometric lower bound for classical parallel repetition of the GHZ game

Paper: *A geometric lower bound for classical parallel repetition of the GHZ game* ([doi:10.5281/zenodo.24700092](https://doi.org/10.5281/zenodo.24700092)).

Julius Chandler, XTT. The results, proofs and Lean formalisation in the paper and in this repository were produced by AI systems in research directed by the author at XTT.

Lean 4 proofs of the main results of the paper: the ball lower bound on the optimal classical winning probability of n parallel GHZ games at every length, the rank bound when one player's response has degree at most two, the strict separation at 277 copies (so every player in every optimal deterministic strategy at 277 copies has a response of degree at least three), the lower bound √3/2 on the repetition rate, and equality under the sharpness hypothesis on the sum–difference exponent.

## Build

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

`Axioms.lean` is not part of the default target; it prints the axioms used by each theorem in the table below. To replay the proofs in the Lean kernel after the build, run `lake env leanchecker -v SumDifference Foundations Entropy`. `VERIFY.md` records the verification of this repository: build, axioms and kernel replay.

## Results

Section numbers refer to the paper. All declarations in the table are in the namespace `SumDifference`, and their files are in `SumDifference/`. `GHZRate.W n` is the maximum number of winning question pairs, so W_n/4^n is the optimal winning probability.

| Result in the paper | Lean declaration | File |
|---|---|---|
| §2, ω_n ≥ (2√3 / (9√(2π(n+2)))) (√3/2)^n for every n ≥ 1 (Lean states it at length n + 1) | `GHZBallPaper.finite_lower` | `GHZBallPaper.lean` |
| §2, ρ ≥ √3/2 | `GHZGaussianRate.sqrt_three_div_two_le_rho` | `GHZGaussianRate.lean` |
| §3, Theorem: Pr[e = 0] ≤ c^d with d = dim D_h, for any one player's response h and arbitrary responses of the others | `GHZQuadraticFilter.degreeFilter_probability` | `GHZQuadraticFilter.lean` |
| §3, D_h = H_h^⊥ and d = n − dim H_h | `GHZQuadraticFilter.degreeFilter_eq_orthogonal`, `GHZQuadraticFilter.finrank_degreeFilter` | `GHZQuadraticFilter.lean` |
| §3, a quadratic response gives the bound c^n | `GHZQuadraticResponse.quadratic_probability` | `GHZQuadraticResponse.lean` |
| §3, liminf dim H_h / n ≥ 1 − log(√3/2)/log c for each player of optimal strategies | `GHZQuadraticFilter.optimal_highCoefficient_liminf` | `GHZQuadraticFilter.lean` |
| §3, finite separation: W_n ≥ (4/9) Σ_{j=k+1}^{n} C(n,j) 3^(n−j) for n = 2k + 1 | `GHZBallPaper.odd_wins` | `GHZBallPaper.lean` |
| §3, W_277 > (2 + √2)^277 | `GHZBallPaper.finite_separation` | `GHZBallPaper.lean` |
| §3, no player in an optimal deterministic strategy at 277 copies has a quadratic response | `GHZBallPaper.optimal_nonquadratic` | `GHZBallPaper.lean` |
| §4, ρ = √3/2 if the ordinary real sum–difference exponent equals log 12 / log 4 | `GHZGaussianRate.rho_eq_of_classical_sharp` | `GHZGaussianRate.lean` |
| §4 (cited companion result): C_3b ≥ log 12 / log 4 | `GaussianLower.classical_ordinary_SD_lower` | `ClassicalLower.lean` |
| §4 (cited companion result): if C_3b = log 12 / log 4, the graph bound holds in every abelian group | `EndpointAbelianTransfer.all_abelian_of_classical_SD` | `EndpointAbelianTransfer.lean` |

The sum–difference exponent is `Foundations.Entropy.SD` in `Foundations/Entropy/OrdinarySD.lean`; the hypothesis of `rho_eq_of_classical_sharp` states that it equals `Endpoint.beta` = log 12 / log 4.

## Scope

Not formalised, all with written proofs in the paper: the union bound over M quadratic tables in §3, the optimum with a common quadratic part, the energy bound, displays (A2)–(A5) of Appendix A, and Appendix B; display (A1) is formalised (`sqrt_three_div_two_le_rho`). Two external results are quoted without formalisation: the upper bound ρ ≤ 0.8866… of Farnamfar and the no-carry bound of Diaconis, Shao and Soundararajan. The table lists the results claimed as formalised; the paper gives written proofs of its other statements.

## Companion papers and note

`companion/` holds the two companion papers cited in §4, `sum-difference-2026-10-08.pdf` (*Lower bounds for sum–difference exponents*, 8 October 2026) and `sum-difference-2026-11-25.pdf` (*The classical sum–difference problem*, 25 November 2026), and the note cited in Appendix A, `lattice-correction-ghz-trilinear-test.md` (*The lattice correction for the GHZ trilinear test*). The two companion results used in §4 are the last two rows of the table above.

## Versions

- Lean toolchain: `leanprover/lean4:v4.32.0`
- mathlib: commit `81a5d257c8e410db227a6665ed08f64fea08e997`

## Licence

Apache 2.0; see `LICENSE`.
