module

public import Taghavi.RoundChart
public import Taghavi.ProductLift
public import Taghavi.RicciChartConnection
public import Taghavi.RicciSmooth

/-! # The round product metric on `Sⁿ × Sᵐ` as a Mathlib `RiemannianBundle`

The metric is induced by the inclusion `incl : Sⁿ × Sᵐ → E × F`:
`g_y(u, w) = ⟪(Dι u)₁, (Dι w)₁⟫ + ⟪(Dι u)₂, (Dι w)₂⟫`.

* `roundMetric`: a `ContMDiffRiemannianMetric` (smooth, positive definite);
* the instances `RiemannianBundle` and `IsContMDiffRiemannianBundle` on the tangent bundle.
-/

@[expose] public section
noncomputable section

namespace Taghavi.RoundMetric
open Bundle Set Filter Function Metric ProductLift Bornology
open scoped Manifold Bundle Topology ContDiff InnerProductSpace RealInnerProductSpace

set_option backward.isDefEq.respectTransparency false

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {n m : ℕ} [Fact (Module.finrank ℝ E = n + 1)] [Fact (Module.finrank ℝ F = m + 1)]

/-- The model vector space of `Sⁿ × Sᵐ`. -/
abbrev Model (n m : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The ambient inner product of `E × F`. -/
def prodInner : E × F →L[ℝ] E × F →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (ContinuousLinearMap.fst ℝ E F) (ContinuousLinearMap.fst ℝ E F) +
    (innerSL ℝ).bilinearComp (ContinuousLinearMap.snd ℝ E F) (ContinuousLinearMap.snd ℝ E F)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] theorem prodInner_apply (a b : E × F) : prodInner a b = ⟪a.1, b.1⟫ + ⟪a.2, b.2⟫ := rfl

/-- The induced metric at `y`, written on the model vector space. -/
def roundInner (y : SphereProduct E F) :
    TangentSpace (ProdModel n m) y →L[ℝ] TangentSpace (ProdModel n m) y →L[ℝ] ℝ :=
  (prodInner.bilinearComp (dIncl (n := n) (m := m) y : Model n m →L[ℝ] E × F)
    (dIncl (n := n) (m := m) y : Model n m →L[ℝ] E × F) : Model n m →L[ℝ] Model n m →L[ℝ] ℝ)

theorem roundInner_apply (y : SphereProduct E F) (u w : TangentSpace (ProdModel n m) y) :
    roundInner (n := n) (m := m) y u w = prodInner (dIncl y u) (dIncl y w) := rfl

/-- The retraction inverts the differential of the inclusion. -/
theorem dIncl_left_inverse (y : SphereProduct E F) (u : Model n m) :
    mfderiv 𝓘(ℝ, E × F) (ProdModel n m) (retr y.1 y.2) (incl y) (dIncl y u) = u := by
  have h := PhaseLift.mfderiv_retract (contMDiff_incl (n := n) (m := m))
    (fun q => contMDiffAt_retr y.1 y.2 (incl_ne_zero q).1 (incl_ne_zero q).2) (retr_incl y.1 y.2) y
  exact congrArg (fun L : Model n m →L[ℝ] Model n m => L u) h

theorem dIncl_injective (y : SphereProduct E F) : Injective (dIncl (n := n) (m := m) y) :=
  fun u w h => by rw [← dIncl_left_inverse y u, ← dIncl_left_inverse y w, h]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem norm_le_of_prodInner (a : E × F) : ‖a‖ ^ 2 ≤ prodInner a a := by
  rw [prodInner_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Prod.norm_def]
  rcases le_total ‖a.1‖ ‖a.2‖ with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg ‖a.1‖]
  · rw [max_eq_left h]; nlinarith [sq_nonneg ‖a.2‖]

/-- Smoothness of the induced metric in the tangent trivializations. -/
theorem contMDiff_roundInner :
    ContMDiff (ProdModel n m) ((ProdModel n m).prod 𝓘(ℝ, Model n m →L[ℝ] Model n m →L[ℝ] ℝ)) ∞
      (fun y : SphereProduct E F => TotalSpace.mk' (Model n m →L[ℝ] Model n m →L[ℝ] ℝ)
        (E := fun y : SphereProduct E F =>
          TangentSpace (ProdModel n m) y →L[ℝ] TangentSpace (ProdModel n m) y →L[ℝ] ℝ)
        y (roundInner y)) := by
  intro x0
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply RicciSmooth.contMDiffAt_clm_of_apply
  intro v
  apply RicciSmooth.contMDiffAt_clm_of_apply
  intro w
  set t := trivializationAt (Model n m)
    (TangentSpace (ProdModel n m) : SphereProduct E F → Type _) x0
  have ht : x0 ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hD : ContMDiffAt (ProdModel n m) 𝓘(ℝ, Model n m →L[ℝ] E × F) ∞
      (inTangentCoordinates (ProdModel n m) 𝓘(ℝ, E × F) id incl
        (fun y => mfderiv (ProdModel n m) 𝓘(ℝ, E × F) incl y) x0) x0 :=
    (contMDiff_incl (n := n) (m := m) x0).mfderiv_const (by simp)
  have hv := hD.clm_apply (contMDiffAt_const (c := v))
  have hw := hD.clm_apply (contMDiffAt_const (c := w))
  have hs := ((contMDiffAt_const (c := (prodInner : E × F →L[ℝ] E × F →L[ℝ] ℝ))).clm_apply
    hv).clm_apply hw
  apply hs.congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds ht] with y hy
  rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _)]
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    TangentBundle.continuousLinearMapAt_model_space, ContinuousLinearMap.comp_apply, id]
  rw [← t.symmL_apply (R := ℝ) hy, ← t.symmL_apply (R := ℝ) hy]
  have scalar : (trivializationAt ℝ (Bundle.Trivial (SphereProduct E F) ℝ) x0).linearMapAt ℝ y =
      LinearMap.id := by
    ext; simp
  rw [scalar]
  rfl

/-- **The round product metric** as a smooth Riemannian metric on the tangent bundle. -/
def roundMetric : ContMDiffRiemannianMetric (ProdModel n m) ∞ (Model n m)
    (fun y : SphereProduct E F => TangentSpace (ProdModel n m) y) where
  inner := roundInner
  symm y u w := by
    simp only [roundInner_apply, prodInner_apply]
    rw [real_inner_comm (dIncl y u).1, real_inner_comm (dIncl y u).2]
  pos y u hu := by
    have h0 : dIncl y u ≠ 0 := fun h => hu (dIncl_injective y (h.trans (map_zero _).symm))
    have := norm_le_of_prodInner (dIncl y u)
    rw [roundInner_apply]
    have : 0 < ‖dIncl y u‖ := norm_pos_iff.mpr h0
    nlinarith
  isVonNBounded y := by
    let R : E × F →L[ℝ] Model n m := mfderiv 𝓘(ℝ, E × F) (ProdModel n m) (retr y.1 y.2) (incl y)
    change IsVonNBounded ℝ {u : Model n m | roundInner y u u < 1}
    apply (NormedSpace.isVonNBounded_closedBall ℝ (Model n m) ‖R‖).subset
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖dIncl y u‖ ≤ 1 := by
      have := norm_le_of_prodInner (dIncl y u)
      rw [← roundInner_apply] at this
      nlinarith [norm_nonneg (dIncl y u), hu.out]
    calc ‖u‖ = ‖R (dIncl y u)‖ := (congrArg (fun z : Model n m => ‖z‖) (dIncl_left_inverse y u)).symm
      _ ≤ ‖R‖ * ‖dIncl y u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖R‖ * 1 := by gcongr
      _ = _ := mul_one _
  contMDiff := contMDiff_roundInner

instance roundBundle :
    RiemannianBundle (fun y : SphereProduct E F => TangentSpace (ProdModel n m) y) :=
  ⟨(roundMetric (E := E) (F := F) (n := n) (m := m)).toRiemannianMetric⟩

instance roundBundle_smooth :
    IsContMDiffRiemannianBundle (ProdModel n m) ∞ (Model n m)
      (fun y : SphereProduct E F => TangentSpace (ProdModel n m) y) :=
  ⟨⟨roundInner, contMDiff_roundInner, fun _ _ _ => rfl⟩⟩

/-- The Riemannian inner product is the induced one. -/
theorem inner_eq (y : SphereProduct E F) (u w : TangentSpace (ProdModel n m) y) :
    ⟪u, w⟫ = prodInner (dIncl y u) (dIncl y w) := rfl

end Taghavi.RoundMetric
