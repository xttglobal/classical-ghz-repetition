/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The Euclidean regions used in the ball construction. -/

namespace SumDifference.GHZBallGeometry

open Set MeasureTheory

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def unitBall (n : ℕ) : Set (Space n) := Metric.closedBall 0 1

def successRegion (n : ℕ) : Set (Space n × Space n) :=
  {z | ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 ∧ ‖z.1 + z.2‖ ≤ 1}

def energyRegion (n : ℕ) : Set (Space n × Space n × Space n) :=
  {z | ‖z.1‖ ≤ 1 ∧ ‖z.2.1‖ ≤ 1 ∧ ‖z.2.2‖ ≤ 1 ∧ ‖z.1 + z.2.1 - z.2.2‖ ≤ 1}

noncomputable def unitVolume (n : ℕ) : ℝ := (volume (unitBall n)).toReal

noncomputable def successProbability (n : ℕ) : ℝ :=
  (volume (successRegion n)).toReal / (unitVolume n)^2

noncomputable def energyProbability (n : ℕ) : ℝ :=
  (volume (energyRegion n)).toReal / (unitVolume n)^3

theorem measurableSet_unitBall (n : ℕ) : MeasurableSet (unitBall n) :=
  Metric.isClosed_closedBall.measurableSet

theorem isClosed_successRegion (n : ℕ) : IsClosed (successRegion n) := by
  change IsClosed ({z : Space n × Space n | ‖z.1‖ ≤ 1} ∩
    ({z : Space n × Space n | ‖z.2‖ ≤ 1} ∩
      {z : Space n × Space n | ‖z.1 + z.2‖ ≤ 1}))
  exact (isClosed_le (by fun_prop) continuous_const).inter
    ((isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const))

theorem measurableSet_successRegion (n : ℕ) : MeasurableSet (successRegion n) :=
  (isClosed_successRegion n).measurableSet

theorem isClosed_energyRegion (n : ℕ) : IsClosed (energyRegion n) := by
  change IsClosed ({z : Space n × Space n × Space n | ‖z.1‖ ≤ 1} ∩
    ({z : Space n × Space n × Space n | ‖z.2.1‖ ≤ 1} ∩
      ({z : Space n × Space n × Space n | ‖z.2.2‖ ≤ 1} ∩
        {z : Space n × Space n × Space n | ‖z.1 + z.2.1 - z.2.2‖ ≤ 1})))
  exact (isClosed_le (by fun_prop) continuous_const).inter
    ((isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const)))

theorem measurableSet_energyRegion (n : ℕ) : MeasurableSet (energyRegion n) :=
  (isClosed_energyRegion n).measurableSet

theorem unitVolume_pos (n : ℕ) : 0 < unitVolume n :=
  ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume (0 : Space n) zero_lt_one).ne'
    measure_closedBall_lt_top.ne

end SumDifference.GHZBallGeometry
