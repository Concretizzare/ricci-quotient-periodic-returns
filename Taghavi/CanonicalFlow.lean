module

public import Taghavi.Global
public import Taghavi.FiberScaling
public import Taghavi.SymplecticForm
public import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-! # Rigidity for a given canonical Hamiltonian flow

The field in each chart is recovered from the time derivative at zero. The
only Hamiltonian equation assumed is contraction of the canonical symplectic
form with the velocity of the actual local flow.
-/

@[expose] public section
noncomputable section
namespace Taghavi.Cotangent
open Bundle Set Filter
open scoped Manifold Bundle Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The canonical cotangent form is nondegenerate over real normed spaces. -/
theorem omega_injective : Function.Injective (omega (E := E)) := by
  intro v w he
  apply Prod.ext
  · apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
    intro p
    simpa using congrArg (fun (L : Phase E →L[ℝ] ℝ) => L (0, p)) he
  · ext u
    simpa using congrArg (fun (L : Phase E →L[ℝ] ℝ) => L (u, 0)) he

set_option backward.isDefEq.respectTransparency false in
private theorem omega_continuous : Continuous (omega (E := E)) := by
  let fst := ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)
  let snd := ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)
  have e : Continuous (fun v : Phase E => ContinuousLinearMap.apply ℝ ℝ v.1) :=
    (ContinuousLinearMap.apply ℝ ℝ : E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ).continuous.comp
      continuous_fst
  have h₁ : Continuous (fun v : Phase E => (ContinuousLinearMap.apply ℝ ℝ v.1).comp snd) := e.clm_comp_const _
  have h₂ : Continuous (fun v : Phase E => v.2.comp fst) := continuous_snd.clm_comp_const _
  have : ContinuousSub (Phase E →L[ℝ] ℝ) :=
    IsTopologicalAddGroup.to_continuousSub (G := Phase E →L[ℝ] ℝ)
  exact h₁.sub h₂

private theorem velocity_differentiable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ψ : ℝ × V → V} {t : ℝ} {x : V} (h : ContDiffAt ℝ 2 ψ (t, x)) :
    DifferentiableAt ℝ (fun y => fderiv ℝ ψ (t, y) (1, 0)) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) (t, x) :=
    (h.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have evalD (v : ℝ × V) : HasFDerivAt (fun p => fderiv ℝ ψ p v)
      ((ContinuousLinearMap.apply ℝ V v).comp (fderiv ℝ (fderiv ℝ ψ) (t, x))) (t, x) :=
    (ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp (t, x) hd.hasFDerivAt
  exact ((evalD (1,0)).comp x ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))).differentiableAt

variable {K M : Type*} [TopologicalSpace K] (I : ModelWithCorners ℝ E K)
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold I 1 M]

/-- The entire chart target lying over the phase domain. -/
def chartRegion (P : Set (BundleSpace I M)) (a : BundleSpace I M) : Set (Phase E) :=
  let c := extChartAt (BundleModel I) a
  c.target ∩ c.symm ⁻¹' P

/-- A C² local flow in canonical cotangent coordinates, satisfying
`dH = ω(∂ₜΦ, ·)` at every defined time with both endpoints in the chart. -/
structure IsCanonicalFlow (P : Set (BundleSpace I M)) (D : Set (ℝ × BundleSpace I M))
    (H : BundleSpace I M → ℝ) (φ : ℝ → BundleSpace I M → BundleSpace I M) : Prop
    extends LocalFlowOn I P D φ where
  smooth : ∀ a ∈ P, ∀ p ∈ chartFlowDomain I D φ a (chartRegion I P a),
    ContDiffAt ℝ 2 (chartFlow I a φ) p
  equation : ∀ a ∈ P, ∀ p ∈ chartFlowDomain I D φ a (chartRegion I P a),
    HasFDerivAt (H ∘ (extChartAt (BundleModel I) a).symm)
      (omega (fderiv ℝ (chartFlow I a φ) p (1, 0))) (chartFlow I a φ p)

variable [IsManifold I (1 + 1) M] [I.Boundaryless]
  {P : Set (BundleSpace I M)} {D : Set (ℝ × BundleSpace I M)}
  {φ : ℝ → BundleSpace I M → BundleSpace I M} {H : BundleSpace I M → ℝ}

set_option backward.isDefEq.respectTransparency false in
/-- No field, energy transport, or regularity of the periods is prescribed.
Intrinsic radial invariance and the canonical Hamiltonian flow equation suffice. -/
theorem locallyConstant_of_canonical_periodic_flow (F : IsCanonicalFlow I P D H φ)
    (hom : ∀ y ∈ P, ∀ r : ℝ, 0 < r → H (scaleFiber I r y) = H y)
    (orbits : ∀ y ∈ P, (∃ t : ℝ, 0 < t ∧ (t, y) ∈ D ∧ φ t y = y) ∨
      (∀ t : ℝ, (t, y) ∈ D → φ t y = y)) :
    IsLocallyConstant (fun y : P => H y) := by
  apply locallyConstant_of_periodic_or_stationary I F.toLocalFlowOn _ orbits
  intro a ha
  let c := extChartAt (BundleModel I) a
  let U := chartRegion I P a
  let ψ := chartFlow I a φ
  let X (x : Phase E) := fderiv ℝ ψ (0, x) (1, 0)
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [(isOpen_extChartAt_target (I := BundleModel I) a).mem_nhds hx.1,
      (continuousAt_extChartAt_symm'' hx.1) (F.open_phase.mem_nhds hx.2)] with _ h₁ h₂
    exact ⟨h₁, h₂⟩
  have ge (x : Phase E) (hx : x ∈ U) : ψ (0, x) = x :=
    (congrArg c (F.initial _ hx.2)).trans (c.right_inv hx.1)
  have ini (x : Phase E) (hx : x ∈ U) : (0, x) ∈ chartFlowDomain I D φ a U := by
    refine ⟨hx, F.initial_time _ hx.2, ?_⟩
    change φ 0 (c.symm x) ∈ chartPatch I a U
    rw [F.initial _ hx.2]
    exact ⟨c.map_target hx.1, (c.right_inv hx.1).symm ▸ hx⟩
  have field : DifferentiableOn ℝ X U := by
    intro x hx
    exact (velocity_differentiable (F.smooth a ha (0,x) (ini x hx))).differentiableWithinAt
  have ham (x : Phase E) (hx : x ∈ U) : HasFDerivAt (H ∘ c.symm) (omega (X x)) x := by
    have eq := F.equation a ha (0, x) (ini x hx)
    change HasFDerivAt (H ∘ c.symm) (omega (X x)) (ψ (0, x)) at eq
    rwa [ge x hx] at eq
  have energy : ContDiffOn ℝ 1 (H ∘ c.symm) U := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    exact contDiffAt_one_iff.mpr ⟨fun u => omega (X u), U, hU.mem_nhds hx,
      omega_continuous.comp_continuousOn field.continuousOn, ham⟩
  have x0 : c a ∈ U := by
    refine ⟨mem_extChartAt_target a, ?_⟩
    change c.symm (c a) ∈ P
    rwa [c.left_inv (mem_extChartAt_source a)]
  refine ⟨⟨U, hU, x0, fun _ h => h.1, fun _ h => h.2, X, field, energy, ham,
    chart_homogeneous_of_scaleFiber I hom a (fun _ h => h.1) (fun _ h => h.2),
    F.smooth a ha, ?_⟩⟩
  intro p hp
  have hs : ContDiffAt ℝ 2 ψ p := F.smooth a ha p hp
  have vel : HasDerivAt (fun s => ψ (s, p.2)) (fderiv ℝ ψ p (1, 0)) p.1 :=
    (hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)) (Prod.eta p)
  have unique := (F.equation a ha p hp).unique (ham (ψ p) hp.2.2.2)
  exact vel.congr_deriv (omega_injective unique)

end Taghavi.Cotangent
