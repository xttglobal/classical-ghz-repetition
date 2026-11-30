/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SumDifference

/-! Kernel axioms of the declarations that carry the paper's results.
Run with `lake env lean Axioms.lean` after `lake build`. -/

#print axioms SumDifference.GHZBallPaper.finite_lower
#print axioms SumDifference.GHZGaussianRate.sqrt_three_div_two_le_rho
#print axioms SumDifference.GHZQuadraticFilter.degreeFilter_probability
#print axioms SumDifference.GHZQuadraticFilter.degreeFilter_eq_orthogonal
#print axioms SumDifference.GHZQuadraticFilter.finrank_degreeFilter
#print axioms SumDifference.GHZQuadraticResponse.quadratic_probability
#print axioms SumDifference.GHZQuadraticFilter.optimal_highCoefficient_liminf
#print axioms SumDifference.GHZBallPaper.odd_wins
#print axioms SumDifference.GHZBallPaper.finite_separation
#print axioms SumDifference.GHZBallPaper.optimal_nonquadratic
#print axioms SumDifference.GHZGaussianRate.rho_eq_of_classical_sharp
#print axioms SumDifference.GaussianLower.classical_ordinary_SD_lower
#print axioms SumDifference.EndpointAbelianTransfer.all_abelian_of_classical_SD
