module

public import Taghavi.TaghaviReduction
public import Taghavi.NoEinsteinRoute
public import Taghavi.TangentTransfer

/-! # MO 473763 on `TM ∖ 0`: what is proved and what is assumed

* `round_ricciCompactOrbitsTM`: for the round metric on `S² × S¹`, all solutions of the Ricci
  quotient Hamiltonian on `TM ∖ 0` (with `♭*ω`) stay in compact sets, and global solutions exist.
* `compactVariantTM_of_noEinsteinMetric`: the compact variant on `TM ∖ 0` follows from
  `NoEinsteinMetric (ProdModel 2 1) S2S1`.
* `compactVariantTM_of_gaps`: it follows from the three explicit hypotheses of `NoEinsteinRoute`
  (Bonnet–Myers and Cartan–Hadamard in covering form, `π₁(S²) = 1`). They are **not** proved.
-/

@[expose] public section
noncomputable section

namespace Taghavi.TaghaviFinal
open TaghaviTarget TaghaviReduction NoEinsteinRoute TangentTransfer ProductLift ProductTransfer
open scoped Manifold Topology ContDiff

local instance factThree : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩
local instance factTwo : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨by simp⟩

/-- The round Ricci quotient is differentiable on the punctured cotangent bundle. -/
theorem round_mdifferentiableAt (z : ProductCotangent (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 2)) 2 1)
    (hz : z ∈ FieldRigidity.punctured (ProdModel 2 1) (M := S2S1)) :
    MDifferentiableAt (Cotangent.BundleModel (ProdModel 2 1)) 𝓘(ℝ, ℝ)
      (Musical.hamiltonian (ProdModel 2 1) (RicciTensor.metricRicci (ProdModel 2 1))) z := by
  have ev : Musical.hamiltonian (ProdModel 2 1) (RicciTensor.metricRicci (ProdModel 2 1))
      =ᶠ[𝓝 z] CompactProduct.hamiltonian ∘ productLift o₁ o₂ := by
    filter_upwards [(FieldRigidity.isOpen_punctured (ProdModel 2 1) (M := S2S1)).mem_nhds hz]
      with y hy
    exact RoundMetric.hH_sphereCircle o₁ o₂ y hy
  have hd : MDifferentiableAt (Cotangent.BundleModel (ProdModel 2 1)) 𝓘(ℝ, ℝ)
      (CompactProduct.hamiltonian ∘ productLift o₁ o₂) z :=
    (differentiableAt_hamiltonian (totalSpeed_pos o₁ o₂ hz)).comp_mdifferentiableAt
      ((contMDiff_productLift o₁ o₂ z).mdifferentiableAt (by simp))
  exact hd.congr_of_eventuallyEq ev

/-- For the round metric, `tangentField` satisfies Hamilton's equation for `♭*ω` on `TM ∖ 0`. -/
theorem round_isTransportedHamiltonianField :
    IsTransportedHamiltonianField (ProdModel 2 1)
      (Musical.hamiltonian (ProdModel 2 1) (RicciTensor.metricRicci (M := S2S1) (ProdModel 2 1)))
      (tangentField (ProdModel 2 1)
        (Musical.hamiltonian (ProdModel 2 1) (RicciTensor.metricRicci (M := S2S1) (ProdModel 2 1)))) :=
  isTransportedHamiltonianField_tangentField _ round_mdifferentiableAt

/-- ... and it is the only such field. -/
theorem round_eq_tangentField
    {X : (v : PT) → TangentSpace ((ProdModel 2 1).prod 𝓘(ℝ, Model 2 1)) v}
    (hX : IsTransportedHamiltonianField (ProdModel 2 1)
      (Musical.hamiltonian (ProdModel 2 1) (RicciTensor.metricRicci (M := S2S1) (ProdModel 2 1))) X)
    (v : PT) :
    X v = tangentField (ProdModel 2 1)
      (Musical.hamiltonian (ProdModel 2 1) (RicciTensor.metricRicci (M := S2S1) (ProdModel 2 1))) v :=
  eq_tangentField_of_isTransportedHamiltonianField _ round_mdifferentiableAt hX v

theorem round_ricciCompactOrbitsTM : RicciCompactOrbitsTM :=
  ricciCompactOrbitsTM_of round_ricciCompactOrbits

theorem compactVariantTM_of_noEinsteinMetric
    (h : NoEinsteinMetric (ProdModel 2 1) S2S1) : CompactVariantTM :=
  compactVariantTM_iff.2 (compactVariant_of_noEinsteinMetric h)

theorem compactVariantTM_of_gaps (hM : MyersCoverStatement) (hC : CartanHadamardCoverStatement)
    (hπ : SphereSimplyConnected) : CompactVariantTM :=
  compactVariantTM_of_noEinsteinMetric (noEinsteinMetric_of_gaps hM hC hπ)

end Taghavi.TaghaviFinal
