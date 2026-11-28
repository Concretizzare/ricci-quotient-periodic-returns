module

public import Taghavi.OmegaNaturality
public import Taghavi.FieldRigidity

/-! # The canonical Hamiltonian field, built from the Hamiltonian alone

* `theta_transition`, `omega_transition`: every transition map between two standard
  cotangent charts pulls `θ` back to `θ`, hence preserves `ω` (via
  `omega_preserved_of_theta_pullback`, i.e. Mathlib's `extDeriv_pullback`).
* `hamField H z`: the vector `ω⁻¹ d(H ∘ c_z⁻¹)` computed in the chart centred at `z`.
* `mfderiv_chart_hamField`: in every chart `a` the field reads `ω⁻¹ d(H ∘ c_a⁻¹)`
  (chart independence), hence `isHamiltonianField_hamField`.
-/

@[expose] public section
noncomputable section
namespace Taghavi.SymplecticChart
open Bundle Set Filter Function TopologicalSpace Cotangent
open scoped Manifold Bundle Topology ContDiff

variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
  (I : ModelWithCorners ℝ E K) [TopologicalSpace M] [ChartedSpace K M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem base_mem_of_mem_source {a y : BundleSpace I M}
    (hy : y ∈ (extChartAt (BundleModel I) a).source) : y.1 ∈ (chartAt K a.1).source := by
  change y ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) a).source at hy
  rw [FiberBundle.extChartAt] at hy
  have domain := hy.1
  change y.1 ∈ (trivializationAt E (TangentSpace I) a.1).baseSet ∩
    (trivializationAt ℝ (Bundle.Trivial M ℝ) a.1).baseSet at domain
  exact domain.1

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- In a standard chart, `θ` composed with the chart differential is the intrinsic
tautological form. -/
theorem theta_comp_mfderiv_chart (a y : BundleSpace I M)
    (hy : y ∈ (extChartAt (BundleModel I) a).source) :
    (theta (extChartAt (BundleModel I) a y)).comp
      (mfderiv (BundleModel I) 𝓘(ℝ, Phase E) (extChartAt (BundleModel I) a) y) =
      tautological I y := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by norm_cast)
  have hc := cotangentCoordinatesAt_chart I a.1 y (base_mem_of_mem_source I hy)
  have h := tautological_in_coordinates I _ _ y hc.base hc.covector hc.differentiable
  rw [extChartAt_eq_coordinates I a]
  exact h

/-- Transition map between two standard cotangent charts. -/
def transition (a b : BundleSpace I M) : Phase E → Phase E :=
  extChartAt (BundleModel I) b ∘ (extChartAt (BundleModel I) a).symm

/-- Its natural domain. -/
def transitionDomain (a b : BundleSpace I M) : Set (Phase E) :=
  (extChartAt (BundleModel I) a).target ∩
    (extChartAt (BundleModel I) a).symm ⁻¹' (extChartAt (BundleModel I) b).source

omit [FiniteDimensional ℝ E] in
theorem isOpen_transitionDomain (a b : BundleSpace I M) : IsOpen (transitionDomain I a b) :=
  (continuousOn_extChartAt_symm a).isOpen_inter_preimage (isOpen_extChartAt_target a)
    (isOpen_extChartAt_source b)

omit [FiniteDimensional ℝ E] in
theorem contMDiffAt_chart_symm (a : BundleSpace I M) {x : Phase E}
    (hx : x ∈ (extChartAt (BundleModel I) a).target) :
    ContMDiffAt 𝓘(ℝ, Phase E) (BundleModel I) ∞ (extChartAt (BundleModel I) a).symm x :=
  (contMDiffOn_extChartAt_symm a).contMDiffAt ((isOpen_extChartAt_target a).mem_nhds hx)

omit [FiniteDimensional ℝ E] in
theorem contDiffAt_transition {a b : BundleSpace I M} {x : Phase E}
    (hx : x ∈ transitionDomain I a b) : ContDiffAt ℝ ∞ (transition I a b) x := by
  have hs : (extChartAt (BundleModel I) a).symm x ∈
      (chartAt (ModelProd K (E →L[ℝ] ℝ)) b).source := by
    have := hx.2
    rwa [extChartAt_source] at this
  have h2 : ContMDiffAt (BundleModel I) 𝓘(ℝ, Phase E) ∞ (extChartAt (BundleModel I) b)
      ((extChartAt (BundleModel I) a).symm x) := contMDiffAt_extChartAt' hs
  exact contMDiffAt_iff_contDiffAt.mp (h2.comp x (contMDiffAt_chart_symm I a hx.1))

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
/-- **Transitions of the standard cotangent atlas pull `θ` back to `θ`.** -/
theorem theta_transition {a b : BundleSpace I M} {x : Phase E}
    (hx : x ∈ transitionDomain I a b) :
    (theta (transition I a b x)).comp (fderiv ℝ (transition I a b) x) = theta x := by
  set ca := extChartAt (BundleModel I) a with hca
  set cb := extChartAt (BundleModel I) b with hcb
  set y := ca.symm x with hy
  have hya : y ∈ ca.source := ca.map_target hx.1
  have hyb : y ∈ cb.source := hx.2
  have hsymm : MDifferentiableAt 𝓘(ℝ, Phase E) (BundleModel I) ca.symm x :=
    (contMDiffAt_chart_symm I a hx.1).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt (BundleModel I) 𝓘(ℝ, Phase E) cb y :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hyb)
  have ha : MDifferentiableAt (BundleModel I) 𝓘(ℝ, Phase E) ca y :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hya)
  have e1 : HasFDerivAt (transition I a b)
      ((mfderiv (BundleModel I) 𝓘(ℝ, Phase E) cb y).comp
        (mfderiv 𝓘(ℝ, Phase E) (BundleModel I) ca.symm x)) x :=
    hasMFDerivAt_iff_hasFDerivAt.mp (hb.hasMFDerivAt.comp x hsymm.hasMFDerivAt)
  have e2a : HasFDerivAt (ca ∘ ca.symm)
      ((mfderiv (BundleModel I) 𝓘(ℝ, Phase E) ca y).comp
        (mfderiv 𝓘(ℝ, Phase E) (BundleModel I) ca.symm x)) x :=
    hasMFDerivAt_iff_hasFDerivAt.mp (ha.hasMFDerivAt.comp x hsymm.hasMFDerivAt)
  have ev : (ca ∘ ca.symm) =ᶠ[𝓝 x] id := by
    filter_upwards [(isOpen_extChartAt_target a).mem_nhds hx.1] with x' hx'
    exact ca.right_inv hx'
  have e2 := e2a.unique ((hasFDerivAt_id x).congr_of_eventuallyEq ev)
  have hx' : ca y = x := ca.right_inv hx.1
  apply ContinuousLinearMap.ext
  intro w
  let w' := mfderiv 𝓘(ℝ, Phase E) (BundleModel I) ca.symm x w
  have A := congrArg (fun L => L w') (theta_comp_mfderiv_chart I b y hyb)
  have B := congrArg (fun L => L w') (theta_comp_mfderiv_chart I a y hya)
  have C : mfderiv (BundleModel I) 𝓘(ℝ, Phase E) ca y w' = w :=
    congrArg (fun L : Phase E →L[ℝ] Phase E => L w) e2
  have D : fderiv ℝ (transition I a b) x w = mfderiv (BundleModel I) 𝓘(ℝ, Phase E) cb y w' :=
    congrArg (fun L : Phase E →L[ℝ] Phase E => L w) e1.fderiv
  change theta (cb y) (fderiv ℝ (transition I a b) x w) = theta x w
  simp only [ContinuousLinearMap.comp_apply] at A B
  rw [D]
  exact A.trans (B.symm.trans (congrArg₂ (fun (p v : Phase E) => theta p v) hx' C))

/-- **Transitions of the standard cotangent atlas are symplectic.** -/
theorem omega_transition {a b : BundleSpace I M} {x : Phase E}
    (hx : x ∈ transitionDomain I a b) (u w : Phase E) :
    omega (fderiv ℝ (transition I a b) x u) (fderiv ℝ (transition I a b) x w) = omega u w :=
  omega_preserved_of_theta_pullback ((contDiffAt_transition I hx).of_le (by norm_cast))
    (by filter_upwards [(isOpen_transitionDomain I a b).mem_nhds hx] with y hy
        exact theta_transition I hy) u w

/-! ## The field -/

/-- The Hamiltonian vector in the chart centred at `a`: `ω⁻¹ (d(H ∘ c_a⁻¹))`. -/
def chartField (H : BundleSpace I M → ℝ) (a : BundleSpace I M) (x : Phase E) : Phase E :=
  (omegaEquiv E).symm (fderiv ℝ (H ∘ (extChartAt (BundleModel I) a).symm) x)

/-- The canonical Hamiltonian field: at `z`, the chart vector in the chart centred at
`z` (Mathlib identifies `T_z` with `Phase E` through that very chart). -/
def hamField (H : BundleSpace I M → ℝ) (z : BundleSpace I M) : TangentSpace (BundleModel I) z :=
  chartField I H z (extChartAt (BundleModel I) z z)

omit [FiniteDimensional ℝ E] in
theorem differentiableAt_chart_hamiltonian {H : BundleSpace I M → ℝ} {a y : BundleSpace I M}
    (hH : MDifferentiableAt (BundleModel I) 𝓘(ℝ, ℝ) H y)
    (hy : y ∈ (extChartAt (BundleModel I) a).source) :
    DifferentiableAt ℝ (H ∘ (extChartAt (BundleModel I) a).symm) (extChartAt (BundleModel I) a y) := by
  have hs : MDifferentiableAt 𝓘(ℝ, Phase E) (BundleModel I) (extChartAt (BundleModel I) a).symm
      (extChartAt (BundleModel I) a y) :=
    (contMDiffAt_chart_symm I a ((extChartAt (BundleModel I) a).map_source hy)).mdifferentiableAt
      (by simp)
  have hH' : MDifferentiableAt (BundleModel I) 𝓘(ℝ, ℝ) H
      ((extChartAt (BundleModel I) a).symm (extChartAt (BundleModel I) a y)) := by
    rwa [(extChartAt (BundleModel I) a).left_inv hy]
  exact mdifferentiableAt_iff_differentiableAt.mp (hH'.comp _ hs)

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
/-- The manifold derivative of a chart at `z` is the derivative of the transition
from the chart centred at `z`. -/
theorem mfderiv_chart_eq {a z : BundleSpace I M}
    (hz : z ∈ (extChartAt (BundleModel I) a).source) :
    mfderiv (BundleModel I) 𝓘(ℝ, Phase E) (extChartAt (BundleModel I) a) z =
      fderiv ℝ (transition I z a) (extChartAt (BundleModel I) z z) := by
  have hd : MDifferentiableAt (BundleModel I) 𝓘(ℝ, Phase E) (extChartAt (BundleModel I) a) z :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hz)
  have hw : writtenInExtChartAt (BundleModel I) 𝓘(ℝ, Phase E) z (extChartAt (BundleModel I) a) =
      transition I z a := by
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp]
    rfl
  rw [hd.mfderiv_abuse, hw, (BundleModel I).range_eq_univ, fderivWithin_univ]

set_option backward.isDefEq.respectTransparency false in
/-- **Chart independence.** In every standard chart containing `z`, the image of
`hamField H z` is the chart Hamiltonian vector `ω⁻¹ d(H ∘ c_a⁻¹)`. -/
theorem mfderiv_chart_hamField {H : BundleSpace I M → ℝ} {a z : BundleSpace I M}
    (hH : MDifferentiableAt (BundleModel I) 𝓘(ℝ, ℝ) H z)
    (hz : z ∈ (extChartAt (BundleModel I) a).source) :
    mfderiv (BundleModel I) 𝓘(ℝ, Phase E) (extChartAt (BundleModel I) a) z (hamField I H z) =
      chartField I H a (extChartAt (BundleModel I) a z) := by
  have hzz : z ∈ (extChartAt (BundleModel I) z).source := mem_extChartAt_source z
  have hx0 : extChartAt (BundleModel I) z z ∈ transitionDomain I z a := by
    refine ⟨(extChartAt (BundleModel I) z).map_source hzz, ?_⟩
    change (extChartAt (BundleModel I) z).symm (extChartAt (BundleModel I) z z) ∈
      (extChartAt (BundleModel I) a).source
    rw [(extChartAt (BundleModel I) z).left_inv hzz]
    exact hz
  have hx1 : extChartAt (BundleModel I) a z ∈ transitionDomain I a z := by
    refine ⟨(extChartAt (BundleModel I) a).map_source hz, ?_⟩
    change (extChartAt (BundleModel I) a).symm (extChartAt (BundleModel I) a z) ∈
      (extChartAt (BundleModel I) z).source
    rw [(extChartAt (BundleModel I) a).left_inv hz]
    exact hzz
  have τx0 : transition I z a (extChartAt (BundleModel I) z z) = extChartAt (BundleModel I) a z := by
    change extChartAt (BundleModel I) a
      ((extChartAt (BundleModel I) z).symm (extChartAt (BundleModel I) z z)) = _
    rw [(extChartAt (BundleModel I) z).left_inv hzz]
  have σx1 : transition I a z (extChartAt (BundleModel I) a z) = extChartAt (BundleModel I) z z := by
    change extChartAt (BundleModel I) z
      ((extChartAt (BundleModel I) a).symm (extChartAt (BundleModel I) a z)) = _
    rw [(extChartAt (BundleModel I) a).left_inv hz]
  have dHa := differentiableAt_chart_hamiltonian I hH hz
  have dτ : DifferentiableAt ℝ (transition I z a) (extChartAt (BundleModel I) z z) :=
    (contDiffAt_transition I hx0).differentiableAt (by simp)
  have dσ : DifferentiableAt ℝ (transition I a z) (extChartAt (BundleModel I) a z) :=
    (contDiffAt_transition I hx1).differentiableAt (by simp)
  -- `H ∘ c_z⁻¹ = (H ∘ c_a⁻¹) ∘ τ` near the base point
  have ev : H ∘ (extChartAt (BundleModel I) z).symm =ᶠ[𝓝 (extChartAt (BundleModel I) z z)]
      (H ∘ (extChartAt (BundleModel I) a).symm) ∘ transition I z a := by
    filter_upwards [(isOpen_transitionDomain I z a).mem_nhds hx0] with x hx
    change H _ = H ((extChartAt (BundleModel I) a).symm
      (extChartAt (BundleModel I) a ((extChartAt (BundleModel I) z).symm x)))
    rw [(extChartAt (BundleModel I) a).left_inv hx.2]
  have chain : fderiv ℝ (H ∘ (extChartAt (BundleModel I) z).symm) (extChartAt (BundleModel I) z z) =
      (fderiv ℝ (H ∘ (extChartAt (BundleModel I) a).symm) (extChartAt (BundleModel I) a z)).comp
        (fderiv ℝ (transition I z a) (extChartAt (BundleModel I) z z)) := by
    rw [ev.fderiv_eq, fderiv_comp _ (τx0.symm ▸ dHa) dτ, τx0]
  -- `τ ∘ σ = id` near `c_a z`
  have ev2 : transition I z a ∘ transition I a z =ᶠ[𝓝 (extChartAt (BundleModel I) a z)] id := by
    filter_upwards [(isOpen_transitionDomain I a z).mem_nhds hx1] with x hx
    change extChartAt (BundleModel I) a ((extChartAt (BundleModel I) z).symm
      (extChartAt (BundleModel I) z ((extChartAt (BundleModel I) a).symm x))) = x
    rw [(extChartAt (BundleModel I) z).left_inv hx.2, (extChartAt (BundleModel I) a).right_inv hx.1]
  have inv : (fderiv ℝ (transition I z a) (extChartAt (BundleModel I) z z)).comp
      (fderiv ℝ (transition I a z) (extChartAt (BundleModel I) a z)) =
      ContinuousLinearMap.id ℝ (Phase E) := by
    have h := fderiv_comp (extChartAt (BundleModel I) a z) (σx1.symm ▸ dτ) dσ
    rw [σx1, ev2.fderiv_eq, fderiv_id] at h
    exact h.symm
  rw [mfderiv_chart_eq I hz]
  apply omega_injective'
  apply ContinuousLinearMap.ext
  intro w
  set Dτ := fderiv ℝ (transition I z a) (extChartAt (BundleModel I) z z)
  set Dσ := fderiv ℝ (transition I a z) (extChartAt (BundleModel I) a z)
  have hw : Dτ (Dσ w) = w := congrArg (fun L : Phase E →L[ℝ] Phase E => L w) inv
  have X : omega (hamField I H z) =
      fderiv ℝ (H ∘ (extChartAt (BundleModel I) z).symm) (extChartAt (BundleModel I) z z) :=
    omega_omegaEquiv_symm _
  calc omega (Dτ (hamField I H z)) w = omega (Dτ (hamField I H z)) (Dτ (Dσ w)) := by rw [hw]
    _ = omega (hamField I H z) (Dσ w) := omega_transition I hx0 _ _
    _ = fderiv ℝ (H ∘ (extChartAt (BundleModel I) a).symm) (extChartAt (BundleModel I) a z)
          (Dτ (Dσ w)) := by rw [X, chain]; rfl
    _ = omega (chartField I H a (extChartAt (BundleModel I) a z)) w := by
        rw [hw, chartField, omega_omegaEquiv_symm]

/-- The constructed field satisfies `ι_v ω = dH` in every standard chart. -/
theorem isHamiltonianField_hamField [T2Space M] (P : Opens (BundleSpace I M))
    (H : BundleSpace I M → ℝ) (hH : ∀ z ∈ P, MDifferentiableAt (BundleModel I) 𝓘(ℝ, ℝ) H z) :
    FieldRigidity.IsHamiltonianField I P H (fun z => hamField I H z) := by
  intro a z hz
  rw [mfderiv_chart_hamField I (hH z z.2) hz, chartField, omega_omegaEquiv_symm]
  exact (differentiableAt_chart_hamiltonian I (hH z z.2) hz).hasFDerivAt

set_option backward.isDefEq.respectTransparency false in
/-- **Uniqueness.** Any field satisfying `ι_v ω = dH` in every standard chart is the
constructed one; so `hamField` is the canonical Hamiltonian field of `H`. -/
theorem eq_hamField_of_isHamiltonianField [T2Space M] {P : Opens (BundleSpace I M)}
    {H : BundleSpace I M → ℝ} {v : (z : P) → TangentSpace (BundleModel I) z}
    (hv : FieldRigidity.IsHamiltonianField I P H v) (z : P) : v z = hamField I H z := by
  have hzz : (z : BundleSpace I M) ∈ (extChartAt (BundleModel I) (z : BundleSpace I M)).source :=
    mem_extChartAt_source _
  have h := hv (z : BundleSpace I M) z hzz
  have hid : mfderiv (BundleModel I) 𝓘(ℝ, Phase E) (extChartAt (BundleModel I) (z : BundleSpace I M))
      z = ContinuousLinearMap.id ℝ (Phase E) := by
    rw [mfderiv_chart_eq I hzz]
    have ev : transition I (z : BundleSpace I M) z
        =ᶠ[𝓝 (extChartAt (BundleModel I) (z : BundleSpace I M) z)] id := by
      filter_upwards [extChartAt_target_mem_nhds (I := BundleModel I) (z : BundleSpace I M)]
        with x hx
      exact (extChartAt (BundleModel I) (z : BundleSpace I M)).right_inv hx
    rw [ev.fderiv_eq, fderiv_id]
  rw [hid] at h
  apply omega_injective'
  rw [hamField, chartField, omega_omegaEquiv_symm]
  exact h.fderiv.symm

set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Regularity.** If `H` is `C³` on the open phase domain `P`, the constructed field
is a `C²` section of the tangent bundle of `P`. -/
theorem contMDiff_hamField [T2Space M] (P : Opens (BundleSpace I M)) (H : BundleSpace I M → ℝ)
    (hH : ∀ z ∈ P, ContMDiffAt (BundleModel I) 𝓘(ℝ, ℝ) 3 H z) :
    ContMDiff (BundleModel I) (BundleModel I).tangent 2
      (fun z : P => (⟨z, hamField I H z⟩ : TangentBundle (BundleModel I) P)) := by
  intro z0
  rw [contMDiffAt_section]
  have src : ∀ᶠ z : P in 𝓝 z0, (z : BundleSpace I M) ∈
      (extChartAt (BundleModel I) (z0 : BundleSpace I M)).source :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := BundleModel I) (z0 : BundleSpace I M)).mem_nhds
        (mem_extChartAt_source _))
  have coord : (fun z : P =>
      (trivializationAt (Phase E) (TangentSpace (BundleModel I)) z0 ⟨z, hamField I H z⟩).2)
      =ᶠ[𝓝 z0] fun z : P => chartField I H z0 (extChartAt (BundleModel I) (z0 : BundleSpace I M) z) := by
    filter_upwards [src] with z hzs
    rw [TangentBundle.trivializationAt_apply]
    have ev : ((chartAt (ModelProd K (E →L[ℝ] ℝ)) z0).extend (BundleModel I) ∘
        ((chartAt (ModelProd K (E →L[ℝ] ℝ)) z).extend (BundleModel I)).symm)
        =ᶠ[𝓝 (extChartAt (BundleModel I) (z : BundleSpace I M) z)]
          transition I (z : BundleSpace I M) (z0 : BundleSpace I M) := by
      filter_upwards [extChartAt_target_mem_nhds (I := BundleModel I) z] with y hy
      change extChartAt (BundleModel I) z0 ((extChartAt (BundleModel I) z).symm y) =
        extChartAt (BundleModel I) (z0 : BundleSpace I M)
          ((extChartAt (BundleModel I) (z : BundleSpace I M)).symm y)
      rw [FieldRigidity.symm_extChartAt_opens z hy]
      rfl
    rw [(BundleModel I).range_eq_univ, fderivWithin_univ]
    change fderiv ℝ _ (extChartAt (BundleModel I) (z : BundleSpace I M) z) (hamField I H z) = _
    rw [ev.fderiv_eq, ← mfderiv_chart_eq I hzs]
    exact mfderiv_chart_hamField I ((hH z z.2).mdifferentiableAt (by simp)) hzs
  refine ContMDiffAt.congr_of_eventuallyEq ?_ coord
  have hz0 : (z0 : BundleSpace I M) ∈ (extChartAt (BundleModel I) (z0 : BundleSpace I M)).source :=
    mem_extChartAt_source _
  have h3 : ContDiffAt ℝ 3 (H ∘ (extChartAt (BundleModel I) (z0 : BundleSpace I M)).symm)
      (extChartAt (BundleModel I) (z0 : BundleSpace I M) z0) := by
    have hs := contMDiffAt_chart_symm I (z0 : BundleSpace I M)
      ((extChartAt (BundleModel I) (z0 : BundleSpace I M)).map_source hz0)
    have hH' : ContMDiffAt (BundleModel I) 𝓘(ℝ, ℝ) 3 H
        ((extChartAt (BundleModel I) (z0 : BundleSpace I M)).symm
          (extChartAt (BundleModel I) (z0 : BundleSpace I M) z0)) := by
      rw [(extChartAt (BundleModel I) (z0 : BundleSpace I M)).left_inv hz0]
      exact hH z0 z0.2
    exact contMDiffAt_iff_contDiffAt.mp (hH'.comp _ (hs.of_le (by norm_cast)))
  have h2 : ContDiffAt ℝ 2 (fun x => (omegaEquiv E).symm
      (fderiv ℝ (H ∘ (extChartAt (BundleModel I) (z0 : BundleSpace I M)).symm) x))
      (extChartAt (BundleModel I) (z0 : BundleSpace I M) z0) := by
    have hf := h3.fderiv_right (m := 2) (by norm_num)
    have hL : ContDiff ℝ 2 (fun α : Phase E →L[ℝ] ℝ => (omegaEquiv E).symm α) :=
      ContinuousLinearEquiv.contDiff _
    exact hL.contDiffAt.comp _ hf
  have hc : ContMDiffAt (BundleModel I) 𝓘(ℝ, Phase E) 2
      (fun z : P => extChartAt (BundleModel I) (z0 : BundleSpace I M) z) z0 :=
    ((contMDiffAt_extChartAt (n := 2)).comp z0 contMDiff_subtype_val.contMDiffAt)
  exact ContDiffAt.comp_contMDiffAt
    (f := fun z : P => extChartAt (BundleModel I) (z0 : BundleSpace I M) z) (x := z0) h2 hc

/-! ## Ricci: the field is no longer an hypothesis -/

section Ricci
open Musical

variable [T2Space M] [PreconnectedSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-- The canonical Hamiltonian field of the intrinsic Ricci quotient. -/
abbrev ricciField (z : BundleSpace I M) : TangentSpace (BundleModel I) z :=
  hamField I (hamiltonian I (RicciTensor.metricRicci I)) z

/-- **Rigidity, field constructed.** If the Ricci quotient is `C³` off the zero
section, its canonical Hamiltonian field (built here from `H` alone) is a `C²`
Hamiltonian field; if each of its trajectories is stationary or returns, the metric
is Einstein. -/
theorem metricRicci_rigidity_of_C3_hamiltonian
    (hH : ∀ z ∈ FieldRigidity.punctured I (M := M),
      ContMDiffAt (BundleModel I) 𝓘(ℝ, ℝ) 3 (hamiltonian I (RicciTensor.metricRicci I)) z)
    (orbits : ∀ y : FieldRigidity.punctured I (M := M), ricciField I (y : BundleSpace I M) = 0 ∨
      FieldRigidity.Returns I (FieldRigidity.punctured I)
        (fun z => ricciField I (z : BundleSpace I M)) y) :
    ∃ c : ℝ, ∀ x : M, RicciTensor.metricRicci I x = c • innerₗ (TangentSpace I x) :=
  FieldRigidity.metricRicci_rigidity_of_hamiltonian_field I _
    (contMDiff_hamField I _ _ hH)
    (isHamiltonianField_hamField I _ _ fun z hz => (hH z hz).mdifferentiableAt (by simp))
    orbits

/-- Same statement with the hypothesis moved to the Ricci tensor: `C³` regularity of
`metricRicci` as a section of the bundle of bilinear forms. -/
theorem metricRicci_rigidity_of_C3_ricci
    (hRic : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 3
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        (E := fun x => TangentSpace I x →L[ℝ] Fiber I x)
        (RicciTensor.metricRicci I x).toContinuousBilinearMap))
    (orbits : ∀ y : FieldRigidity.punctured I (M := M), ricciField I (y : BundleSpace I M) = 0 ∨
      FieldRigidity.Returns I (FieldRigidity.punctured I)
        (fun z => ricciField I (z : BundleSpace I M)) y) :
    ∃ c : ℝ, ∀ x : M, RicciTensor.metricRicci I x = c • innerₗ (TangentSpace I x) :=
  metricRicci_rigidity_of_C3_hamiltonian I
    (fun z hz => contMDiffAt_hamiltonian (n := 3) I _ hRic z hz) orbits

end Ricci

end Taghavi.SymplecticChart
