import Taghavi.CurvatureBridge
import Taghavi.SpaceFormObstruction
import Taghavi.TangentRigidity

/-! The two trajectory questions from MathOverflow 473763. -/

namespace Taghavi.Solution

open Bundle
open scoped Bundle ContDiff Manifold
open TaghaviTarget NoEinsteinRoute ProductLift ProductTransfer

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

/-- No smooth metric on the sphere–circle product is Einstein. -/
theorem noEinsteinSphereCircle : NoEinsteinMetric (ProdModel 2 1) S2S1 := by
  intro g hg h
  letI : RiemannianBundle (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x) := g
  letI : IsContMDiffRiemannianBundle (ProdModel 2 1) ∞ (Model 2 1)
    (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x) := hg
  letI : NeZero (Module.finrank ℝ (Model 2 1)) := ⟨by rw [finrank_model]; decide⟩
  obtain ⟨c, hc⟩ := h
  obtain ⟨metric, constantCurvature⟩ := CurvatureBridge.exists_spaceFormMetric finrank_model c hc
  exact SpaceFormObstruction.no_spaceFormMetric metric (c / 2) constantCurvature

/-- The compact-confinement example, on the tangent bundle in the original question. -/
theorem compact_confinement : TangentTransfer.CompactVariantTM :=
  TaghaviFinal.compactVariantTM_of_noEinsteinMetric noEinsteinSphereCircle

section Periodic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [PreconnectedSpace M]
  [g : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [hg : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The all-periodic-or-stationary option forces an Einstein metric. -/
theorem periodic_iff_einstein :
    TangentRigidity.stationaryOrReturningTM I (M := M) ↔ IsEinstein I M :=
  TangentRigidity.stationaryOrReturningTM_iff_einstein I

/-- A manifold that admits no Einstein metric cannot realize the periodic option. -/
theorem no_periodic_example (h : NoEinsteinMetric I M) :
    ¬ TangentRigidity.stationaryOrReturningTM I (M := M) :=
  fun hp => h g hg ((periodic_iff_einstein I).mp hp)

end Periodic

end Taghavi.Solution
