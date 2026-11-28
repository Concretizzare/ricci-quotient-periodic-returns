module

public import Taghavi.TaghaviFinal
public import Taghavi.SphereSimplyConnected

/-! # G3 closed: the route to `NoEinsteinMetric` now needs only Bonnet–Myers and Cartan–Hadamard

`SphereSimplyConnected` (`π₁(S²) = 1`, hypothesis G3 of `NoEinsteinRoute`) is now a theorem
(`Sphere.simplyConnectedSpace_sphere_three`). G1 (`MyersCoverStatement`) and
G2 (`CartanHadamardCoverStatement`) remain explicit hypotheses: they are **not** proved.
-/

@[expose] public section

namespace Taghavi.SphereGap
open Bundle TaghaviTarget NoEinsteinRoute TangentTransfer ProductLift ProductTransfer
open scoped Manifold ContDiff Topology

/-- **G3**: `π₁(S²) = 1` for the `S²` of the covering `S² × ℝ → S² × S¹`. -/
theorem sphereSimplyConnected : SphereSimplyConnected :=
  Sphere.simplyConnectedSpace_sphere_three

/-- `NoEinsteinMetric (ProdModel 2 1) S2S1` from G1 and G2 only. -/
theorem noEinsteinMetric_of_myers_cartanHadamard (hM : MyersCoverStatement)
    (hC : CartanHadamardCoverStatement) : NoEinsteinMetric (ProdModel 2 1) S2S1 :=
  noEinsteinMetric_of_gaps hM hC sphereSimplyConnected

/-- The compact variant of MO 473763 on `TM ∖ 0` from G1 and G2 only. -/
theorem compactVariantTM_of_myers_cartanHadamard (hM : MyersCoverStatement)
    (hC : CartanHadamardCoverStatement) : CompactVariantTM :=
  TaghaviFinal.compactVariantTM_of_gaps hM hC sphereSimplyConnected

/-! ## G1 is only needed for simply connected coverings

Now that `S² × ℝ` is simply connected, Bonnet–Myers is only used for simply connected coverings.
This weaker form (G1') concerns only simply connected coverings. -/


/-- **G1' (not proved here).** Bonnet–Myers for simply connected coverings: on a compact
boundaryless 3-manifold, constant curvature `κ > 0` makes every simply connected covering space
compact. -/
def MyersSimplyConnectedCoverStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M], Module.finrank ℝ E = 3 →
    ∀ (_ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)) (κ : ℝ), 0 < κ →
      EinsteinVectors.HasConstantCurvature I (M := M) κ →
      ∀ (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] (p : X → M), IsCoveringMap p →
        CompactSpace X

/-- G1 implies G1'. -/
theorem MyersCoverStatement.simplyConnected (h : MyersCoverStatement) :
    MyersSimplyConnectedCoverStatement :=
  fun E _ _ _ H _ I _ M _ _ _ _ _ hE g hg κ hκ hc X _ _ p hp => h E H I M hE g hg κ hκ hc X p hp

/-- **`NoEinsteinMetric (ProdModel 2 1) S2S1` from G1' and G2.** -/
theorem noEinsteinMetric_of_myersSimplyConnected (hM : MyersSimplyConnectedCoverStatement)
    (hC : CartanHadamardCoverStatement) : NoEinsteinMetric (ProdModel 2 1) S2S1 := by
  intro g hg hE
  obtain ⟨c, hc⟩ := hE
  have hκ := EinsteinVectors.hasConstantCurvature_of_einstein (ProdModel 2 1) (M := S2S1)
    finrank_model c hc
  have : SimplyConnectedSpace S2 := sphereSimplyConnected
  have := simplyConnected_prod_real (S := S2)
  rcases lt_or_ge 0 (c / 2) with hpos | hneg
  · exact not_compactSpace_sphere_prod_real
      (hM (Model 2 1) _ (ProdModel 2 1) S2S1 finrank_model g hg (c / 2) hpos hκ _ cover
        isCoveringMap_cover)
  · obtain ⟨φ⟩ := hC (Model 2 1) _ (ProdModel 2 1) S2S1 finrank_model g hg (c / 2) hneg hκ _ cover
      isCoveringMap_cover
    have hrank : 1 < Module.rank ℝ (Model 2 1) := by
      rw [← Module.finrank_eq_rank, finrank_model]
      norm_num
    exact (compact_prod_real_not_homeomorph (S := S2) hrank).false φ

/-- The compact variant of MO 473763 on `TM ∖ 0` from G1' and G2. -/
theorem compactVariantTM_of_myersSimplyConnected (hM : MyersSimplyConnectedCoverStatement)
    (hC : CartanHadamardCoverStatement) : CompactVariantTM :=
  TaghaviFinal.compactVariantTM_of_noEinsteinMetric (noEinsteinMetric_of_myersSimplyConnected hM hC)

end Taghavi.SphereGap
