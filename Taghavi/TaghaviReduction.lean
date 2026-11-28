module

public import Taghavi.TaghaviTarget
public import Taghavi.RoundGlobal

/-! # Reduction of the compact variant of MO 473763 to the non-existence of Einstein metrics

The round product metric on `S² × S¹` satisfies `RicciCompactOrbits` (`round_ricciCompactOrbits`),
so the whole compact variant follows from `NoEinsteinMetric (ProdModel 2 1) S2S1` alone
(`compactVariant_of_noEinsteinMetric`). That hypothesis is **not** proved here.
-/

@[expose] public section
noncomputable section

namespace Taghavi.TaghaviReduction
open Bundle Set Metric ProductLift ProductTransfer TaghaviTarget
open scoped Manifold ContDiff

local instance factThree : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩
local instance factTwo : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨by simp⟩

/-- A base point of `S²` (only a conventional value of the retraction at the origin). -/
def o₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
/-- A base point of `S¹`. -/
def o₂ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- **The round product metric on `S² × S¹` has all solutions in compact sets.** -/
theorem round_ricciCompactOrbits : RicciCompactOrbits := fun y => by
  obtain ⟨K, hK, hKsub, hyK, hall⟩ := RoundMetric.sphereCircle_confinement o₁ o₂ y
  obtain ⟨h0, hγ, -⟩ := RoundGlobal.sphereCircle_global o₁ o₂ y
  exact ⟨K, hK, hKsub, hyK, ⟨_, h0, hγ⟩, hall⟩

/-- **Reduction.** The compact variant of MO 473763, witnessed by `S² × S¹` with the round
metric, follows from the non-existence of Einstein metrics on `S² × S¹`. -/
theorem compactVariant_of_noEinsteinMetric (h : NoEinsteinMetric (ProdModel 2 1) S2S1) :
    CompactVariant :=
  ⟨h, RoundMetric.roundBundle, RoundMetric.roundBundle_smooth, round_ricciCompactOrbits⟩

/-- Sanity check of the quantifier: `NoEinsteinMetric` applies in particular to the round metric
(the global instance of `RoundMetric`). -/
theorem not_isEinstein_round_of_noEinsteinMetric (h : NoEinsteinMetric (ProdModel 2 1) S2S1) :
    ¬ IsEinstein (ProdModel 2 1) S2S1 :=
  h _ _

end Taghavi.TaghaviReduction
