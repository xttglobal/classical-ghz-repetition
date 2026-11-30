# Verification record

Checked on 30 November 2026 from a clean copy of this repository (no build cache), with Lean 4.32.0 and mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`.

## Sources

SHA-256 of the sorted list of SHA-256 sums of every `.lean` file, the lakefile, `lake-manifest.json` and `lean-toolchain`: `325e8d11dd979bdf671f31bf0acfe6d21c61fee1e6cee272ecaf924e9ffac6e5`. To reproduce, run this at the repository root:

```sh
find . -path ./.lake -prune -o -type f \( -name '*.lean' -o -name 'lakefile.*' -o -name 'lake-manifest.json' -o -name 'lean-toolchain' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

## Build

`lake build` succeeded (8756 jobs, including the dependencies).

## Axioms

`lake env lean Axioms.lean` reports that all 13 declarations listed there depend only on `propext`, `Classical.choice` and `Quot.sound`:

```
'SumDifference.GHZBallPaper.finite_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumDifference.GHZGaussianRate.sqrt_three_div_two_le_rho' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumDifference.GHZQuadraticFilter.degreeFilter_probability' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumDifference.GHZQuadraticFilter.degreeFilter_eq_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumDifference.GHZQuadraticFilter.finrank_degreeFilter' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumDifference.GHZQuadraticResponse.quadratic_probability' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumDifference.GHZQuadraticFilter.optimal_highCoefficient_liminf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SumDifference.GHZBallPaper.odd_wins' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumDifference.GHZBallPaper.finite_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumDifference.GHZBallPaper.optimal_nonquadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumDifference.GHZGaussianRate.rho_eq_of_classical_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumDifference.GaussianLower.classical_ordinary_SD_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumDifference.EndpointAbelianTransfer.all_abelian_of_classical_SD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Kernel replay

`lake env leanchecker -v SumDifference Foundations Entropy` replayed all 101 project modules in the Lean kernel, exit code 0.

## Source scan

Outside comments, the project sources contain no `sorry`, `admit`, `axiom` declaration, `native_decide`, `implemented_by` or `@[extern]`.

## Notes

`companion/` holds the two companion papers cited in §4 of the paper and the note on the lattice correction cited in Appendix A.
