module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.MeanValue
public import Taghavi
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! # The Liouville form in cotangent coordinates

For a normed real vector space `E`, cotangent coordinates consist of a point of `E`
and a continuous linear functional on `E`. We use the sign convention `ω = -dθ`.
-/

@[expose] public section
noncomputable section
namespace Taghavi.Cotangent
open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Phase (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E × (E →L[ℝ] ℝ)

/-- The tautological form evaluates the covector on the base component of a vector. -/
def theta (z : Phase E) : Phase E →L[ℝ] ℝ :=
  z.2.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ))

/-- Contraction of the canonical symplectic form with its first vector. -/
def omega (v : Phase E) : Phase E →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v.1).comp (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)) -
    v.2.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ))

@[simp] theorem theta_apply (z w : Phase E) : theta z w = z.2 w.1 := rfl
@[simp] theorem omega_apply (v w : Phase E) : omega v w = w.2 v.1 - v.2 w.1 := rfl

@[simp] theorem omega_zero : omega (0 : Phase E) = 0 := by
  apply ContinuousLinearMap.ext
  intro w
  change w.2 0 - 0 = 0
  simp

/-- Invariance of the tautological form under a cotangent change of coordinates.
The position map projects to `f`, and the new covector composed with the base
Jacobian `A` is the original covector. No one-form identity is assumed. -/
theorem theta_under_cotangent_coordinate_change {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {lift : Phase E → Phase F} {z : Phase E}
    {A : E →L[ℝ] F} {B : Phase E →L[ℝ] Phase F}
    (df : HasFDerivAt f A z.1) (dLift : HasFDerivAt lift B z)
    (projects : ∀ᶠ y in 𝓝 z, (lift y).1 = f y.1) (covector : (lift z).2.comp A = z.2) :
    (theta (lift z)).comp B = theta z := by
  let baseE := ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)
  let baseF := ContinuousLinearMap.fst ℝ F (F →L[ℝ] ℝ)
  have da := baseF.hasFDerivAt.comp z dLift
  have db := df.comp z baseE.hasFDerivAt
  have eq := da.unique (db.congr_of_eventuallyEq projects)
  apply ContinuousLinearMap.ext
  intro w
  change (lift z).2 (B w).1 = z.2 w.1
  have base : (B w).1 = A w.1 := congrArg (fun (C : Phase E →L[ℝ] F) => C w) eq
  rw [base, ← covector]
  rfl

/-- Euler's identity for a differentiable Hamiltonian constant on positive covector rays. -/
theorem theta_hamiltonian_zero {H : Phase E → ℝ} {z X : Phase E}
    (hamilton : HasFDerivAt H (omega X) z)
    (homogeneous : ∀ r : ℝ, 0 < r → H (z.1, r • z.2) = H z) : theta z X = 0 := by
  let c (r : ℝ) : Phase E := (z.1, r • z.2)
  have dc : HasDerivAt c (0, z.2) 1 := by
    simpa [c] using (hasDerivAt_const (1 : ℝ) z.1).prodMk ((hasDerivAt_id' (1 : ℝ)).smul_const z.2)
  have dh := hamilton.comp_hasDerivAt_of_eq 1 dc (by simp [c])
  have same : H ∘ c =ᶠ[𝓝 (1 : ℝ)] fun _ => H z := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact homogeneous r hr
  have d0 := (hasDerivAt_const (1 : ℝ) (H z)).congr_of_eventuallyEq same
  simpa using dh.unique d0

/-- Differentiating `θ(X)=0` in direction `w` supplies the term in the variational equation. -/
theorem derivative_theta_hamiltonian_zero {X : Phase E → Phase E} {z : Phase E}
    {L : Phase E →L[ℝ] Phase E} (dX : HasFDerivAt X L z)
    (hz : ∀ᶠ y in 𝓝 z, theta y (X y) = 0) (w : Phase E) :
    z.2 (L w).1 + w.2 (X z).1 = 0 := by
  let first := ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)
  let second := ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)
  have h1 : HasFDerivAt (fun y : Phase E => (X y).1) (first.comp L) z := first.hasFDerivAt.comp z dX
  have h2 : HasFDerivAt (fun y : Phase E => y.2) second z := second.hasFDerivAt
  have dv := h2.clm_apply h1
  have d0 : HasFDerivAt (fun y : Phase E => y.2 (X y).1) 0 z :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).congr_of_eventuallyEq hz
  have eq := congrArg (fun (a : Phase E →L[ℝ] ℝ) => a w) (dv.unique d0)
  simpa [first, second] using eq

/-- The derivative of the Liouville form on a solution of the linearized flow
is minus the energy differential applied to that variation. -/
theorem hasDerivAt_theta_variation {X : Phase E → Phase E} {c W : ℝ → Phase E}
    {t : ℝ} {L : Phase E →L[ℝ] Phase E} (dX : HasFDerivAt X L (c t))
    (hz : ∀ᶠ y in 𝓝 (c t), theta y (X y) = 0)
    (dc : HasDerivAt c (X (c t)) t) (dW : HasDerivAt W (L (W t)) t) :
    HasDerivAt (fun s => theta (c s) (W s)) (-omega (X (c t)) (W t)) t := by
  let first := ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)
  let second := ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)
  have dp := second.hasFDerivAt.comp_hasDerivAt t dc
  have dq := first.hasFDerivAt.comp_hasDerivAt t dW
  have eq : (X (c t)).2 (W t).1 + (c t).2 (L (W t)).1 = -omega (X (c t)) (W t) := by
    have h := derivative_theta_hamiltonian_zero dX hz (W t)
    rw [omega_apply]
    linarith
  rw [← eq]
  exact dp.clm_apply dq

/-- Energy conservation on a finite interval for Hamilton's equations in a cotangent chart. -/
theorem energy_on_segment {H : Phase E → ℝ} {c : ℝ → Phase E} {X : Phase E → Phase E}
    {T : ℝ} (dH : ∀ s ∈ Icc 0 T, HasFDerivAt H (omega (X (c s))) (c s))
    (dc : ∀ s ∈ Icc 0 T, HasDerivAt c (X (c s)) s) :
    ∀ s ∈ Icc 0 T, H (c s) = H (c 0) := by
  have de (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt (H ∘ c) 0 s := by
    simpa using (dH s hs).comp_hasDerivAt s (dc s hs)
  exact constant_of_has_deriv_right_zero
    (fun s hs => (de s hs).continuousAt.continuousWithinAt)
    (fun s hs => (de s (Ico_subset_Icc_self hs)).hasDerivWithinAt)

/-- The actual pullback along a finite Hamiltonian flow segment. The assumptions
express the flow equation on neighboring initial points, its spatial derivative `J`,
and the linearized ordinary differential equation for the chosen variation `J s w`.
The energy conservation and the change of the one-form are conclusions. -/
theorem pullback_on_segment {H : Phase E → ℝ} {X : Phase E → Phase E} {U : Set (Phase E)}
    (hU : IsOpen U) (hamilton : ∀ x ∈ U, HasFDerivAt H (omega (X x)) x)
    (homogeneous : ∀ x ∈ U, ∀ r : ℝ, 0 < r → H (x.1, r • x.2) = H x)
    {flow : ℝ → Phase E → Phase E} {z w : Phase E} {T : ℝ} (hT : 0 ≤ T)
    (start : flow 0 =ᶠ[𝓝 z] id)
    (neighboring : ∀ᶠ y in 𝓝 z, ∀ s ∈ Icc 0 T,
      flow s y ∈ U ∧ HasDerivAt (fun u => flow u y) (X (flow s y)) s)
    {J L : ℝ → Phase E →L[ℝ] Phase E}
    (space : ∀ s ∈ Icc 0 T, HasFDerivAt (flow s) (J s) z)
    (field : ∀ s ∈ Icc 0 T, HasFDerivAt X (L s) (flow s z))
    (variation : ∀ s ∈ Icc 0 T, HasDerivAt (fun u => J u w) (L s (J s w)) s) :
    theta (flow T z) (J T w) = theta z w - T * omega (X z) w := by
  have zeroMem := left_mem_Icc.mpr hT
  have endMem := right_mem_Icc.mpr hT
  have initial : flow 0 z = z := start.self_of_nhds
  have orbit := neighboring.self_of_nhds
  have zU : z ∈ U := initial ▸ (orbit 0 zeroMem).1
  have J0 : J 0 = ContinuousLinearMap.id ℝ (Phase E) :=
    (space 0 zeroMem).unique ((hasFDerivAt_id z).congr_of_eventuallyEq start)
  have energy (s : ℝ) (hs : s ∈ Icc 0 T) : omega (X (flow s z)) (J s w) = omega (X z) w := by
    have same : H ∘ flow s =ᶠ[𝓝 z] H := by
      filter_upwards [neighboring, start] with y hy hy0
      have conserved := energy_on_segment (fun t ht => hamilton _ (hy t ht).1)
        (fun t ht => (hy t ht).2) s hs
      exact conserved.trans (congrArg H hy0)
    have diff := (hamilton _ (orbit s hs).1).comp z (space s hs)
    exact congrArg (fun (a : Phase E →L[ℝ] ℝ) => a w)
      (diff.unique ((hamilton z zU).congr_of_eventuallyEq same))
  let a (s : ℝ) := theta (flow s z) (J s w) + s * omega (X z) w
  have da (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt a 0 s := by
    have hz : ∀ᶠ y in 𝓝 (flow s z), theta y (X y) = 0 := by
      filter_upwards [hU.mem_nhds (orbit s hs).1] with y hy
      exact theta_hamiltonian_zero (hamilton y hy) (homogeneous y hy)
    have dh := hasDerivAt_theta_variation (field s hs) hz (orbit s hs).2 (variation s hs)
    rw [energy s hs] at dh
    simpa only [a, one_mul, neg_add_cancel] using dh.fun_add ((hasDerivAt_id' s).mul_const (omega (X z) w))
  have const := constant_of_has_deriv_right_zero (fun s hs => (da s hs).continuousAt.continuousWithinAt)
    (fun s hs => (da s (Ico_subset_Icc_self hs)).hasDerivWithinAt) T endMem
  simpa [a, initial, J0, eq_sub_iff_add_eq] using const

/-- A finite flow segment in one cotangent chart, with its spatial differential
and its variational equation. All neighborhoods and equations are local in time
and initial point. No claim of completeness is built into the data. -/
structure VariationalSegment (U : Set (Phase E)) (X : Phase E → Phase E)
    (flow : ℝ × Phase E → Phase E) (z : Phase E) (T : ℝ) where
  J : ℝ → Phase E →L[ℝ] Phase E
  L : ℝ → Phase E →L[ℝ] Phase E
  B : (ℝ × Phase E) →L[ℝ] Phase E
  initial : (fun y => flow (0, y)) =ᶠ[𝓝 z] id
  nearby : ∀ᶠ y in 𝓝 z, ∀ s ∈ Icc 0 T,
    flow (s, y) ∈ U ∧ HasDerivAt (fun u => flow (u, y)) (X (flow (s, y))) s
  spatial : ∀ s ∈ Icc 0 T, HasFDerivAt (fun y => flow (s, y)) (J s) z
  field : ∀ s ∈ Icc 0 T, HasFDerivAt X (L s) (flow (s, z))
  variational : ∀ w, ∀ s ∈ Icc 0 T,
    HasDerivAt (fun u => J u w) (L s (J s w)) s
  joint : HasFDerivAt flow B (T, z)

/-- A nonconstant degree-zero Hamiltonian in an open connected cotangent chart
has a regular point without a positive return along a variational flow segment
contained in that chart. Equivalently, the stated return condition forces constancy. -/
theorem constant_of_periodic_hamiltonian_flow {H : Phase E → ℝ} {X : Phase E → Phase E}
    {U : Set (Phase E)} (hU : IsOpen U) (connected : IsPreconnected U) (hH : ContDiffOn ℝ 1 H U)
    (hamilton : ∀ x ∈ U, HasFDerivAt H (omega (X x)) x)
    (homogeneous : ∀ x ∈ U, ∀ r : ℝ, 0 < r → H (x.1, r • x.2) = H x)
    (flow : ℝ × Phase E → Phase E)
    (periodic : ∀ z ∈ U, fderiv ℝ H z ≠ 0 → ∃ T : ℝ, 0 < T ∧
      Nonempty (VariationalSegment U X flow z T) ∧ flow (T, z) = z) :
    ∃ c : ℝ, ∀ z ∈ U, H z = c := by
  let available : Set (ℝ × Phase E) := {p | Nonempty (VariationalSegment U X flow p.2 p.1)}
  apply Taghavi.constant_of_periodic_coordinate_flow H flow available U hU connected hH periodic
  intro z hz regular T hT hs returns
  obtain ⟨seg⟩ := hs
  have endMem : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  have columnTime : seg.B (1, 0) = X z := by
    have dc := (hasDerivAt_id' T).prodMk (hasDerivAt_const T z)
    have d1 := seg.joint.comp_hasDerivAt_of_eq T dc rfl
    exact (d1.unique (seg.nearby.self_of_nhds T endMem).2).trans (congrArg X returns)
  have columnSpace (w : Phase E) : seg.B (0, w) = seg.J T w := by
    have ds := (hasFDerivAt_const (𝕜 := ℝ) T z).prodMk (hasFDerivAt_id z)
    have eq := (seg.joint.comp z ds).unique (seg.spatial T endMem)
    exact congrArg (fun (L : Phase E →L[ℝ] Phase E) => L w) eq
  refine ⟨seg.B, theta z, seg.joint, ?_, ?_, ?_⟩
  · intro w
    have identity := pullback_on_segment hU hamilton homogeneous hT.le seg.initial seg.nearby
      seg.spatial seg.field (seg.variational w)
    rw [columnSpace, (hamilton z hz).fderiv]
    simpa [returns] using identity
  · rw [columnTime]
    exact theta_hamiltonian_zero (hamilton z hz) (homogeneous z hz)
  · intro stationary
    apply regular
    rw [(hamilton z hz).fderiv, ← columnTime, stationary, omega_zero]

end Taghavi.Cotangent

namespace Taghavi.Cotangent
open Bundle
open scoped Manifold Bundle Topology
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
variable (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The dual of the tangent space at q. The scalar target is the trivial real line bundle. -/
abbrev Fiber (q : M) := TangentSpace I q →L[ℝ] Bundle.Trivial M ℝ q

/-- The total space of the dual tangent bundle. -/
abbrev BundleSpace (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :=
  Bundle.TotalSpace (E →L[ℝ] ℝ) (Fiber I : M → Type _)

/-- The product model for the cotangent bundle atlas. -/
abbrev BundleModel := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)

/-- The intrinsic Liouville covector at z is z applied after the tangent map of the projection. -/
def tautological (z : BundleSpace I M) : TangentSpace (BundleModel I) z →L[ℝ] ℝ :=
  z.2.comp (mfderiv (BundleModel I) I (π (E →L[ℝ] ℝ) (Fiber I : M → Type _)) z)

/-- A differentiable one-form section pulls the tautological form back to itself. -/
theorem pullback_by_section (α : ∀ q : M, Fiber I q) (q : M)
    (hα : MDifferentiableAt I (BundleModel I) (fun x => (⟨x, α x⟩ : BundleSpace I M)) q) :
    (tautological I (⟨q, α q⟩ : BundleSpace I M)).comp
      (mfderiv I (BundleModel I) (fun x => (⟨x, α x⟩ : BundleSpace I M)) q) = α q := by
  let σ (x : M) : BundleSpace I M := ⟨x, α x⟩
  let pr : BundleSpace I M → M := π (E →L[ℝ] ℝ) (Fiber I : M → Type _)
  have hp : MDifferentiableAt (BundleModel I) I pr (σ q) := Bundle.mdifferentiableAt_proj _
  have chain := mfderiv_comp q hp hα
  change mfderiv I I id q = _ at chain
  rw [mfderiv_id] at chain
  apply ContinuousLinearMap.ext
  intro w
  change (α q) ((mfderiv (BundleModel I) I pr (σ q)) ((mfderiv I (BundleModel I) σ q) w)) = α q w
  exact congrArg (α q) (congrArg (fun (L : TangentSpace I q →L[ℝ] TangentSpace I q) => L w) chain.symm)

/-- Naturality for a differentiable lift over a base map: the covector at the
image, composed with the base differential, is the covector at the source. -/
theorem tautological_natural {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] (I' : ModelWithCorners ℝ F K)
    [TopologicalSpace N] [ChartedSpace K N] [IsManifold I' 1 N]
    (f : M → N) (cov : ∀ z : BundleSpace I M, Fiber I' (f z.1)) (z : BundleSpace I M)
    (hf : MDifferentiableAt I I' f z.1)
    (hcov : (cov z).comp (mfderiv I I' f z.1) = z.2)
    (hlift : MDifferentiableAt (BundleModel I) (BundleModel I')
      (fun y : BundleSpace I M => (⟨f y.1, cov y⟩ : BundleSpace I' N)) z) :
    (tautological I' (⟨f z.1, cov z⟩ : BundleSpace I' N)).comp
      (mfderiv (BundleModel I) (BundleModel I')
        (fun y : BundleSpace I M => (⟨f y.1, cov y⟩ : BundleSpace I' N)) z) = tautological I z := by
  let lift (y : BundleSpace I M) : BundleSpace I' N := ⟨f y.1, cov y⟩
  let pr : BundleSpace I M → M := π (E →L[ℝ] ℝ) (Fiber I : M → Type _)
  let pr' : BundleSpace I' N → N := π (F →L[ℝ] ℝ) (Fiber I' : N → Type _)
  have hp : MDifferentiableAt (BundleModel I) I pr z := Bundle.mdifferentiableAt_proj _
  have hp' : MDifferentiableAt (BundleModel I') I' pr' (lift z) := Bundle.mdifferentiableAt_proj _
  have left := mfderiv_comp z hp' hlift
  have right := mfderiv_comp z hf hp
  have eq := left.symm.trans right
  apply ContinuousLinearMap.ext
  intro v
  change cov z ((mfderiv (BundleModel I') I' pr' (lift z)) ((mfderiv (BundleModel I) (BundleModel I') lift z) v)) = z.2 ((mfderiv (BundleModel I) I pr z) v)
  rw [← hcov]
  exact congrArg (cov z) (congrArg (fun (L : TangentSpace (BundleModel I) z →L[ℝ] TangentSpace I' (f z.1)) => L v) eq)

/-- In position and momentum coordinates the intrinsic tautological form is exactly
`theta`. The momentum coordinate `p` is characterized by its evaluation on the
base Jacobian. The derivative of the lifted coordinates is computed on the manifold. -/
theorem tautological_in_coordinates {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : M → F) (p : BundleSpace I M → F →L[ℝ] ℝ) (z : BundleSpace I M)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f z.1)
    (hcov : (p z).comp (mfderiv I 𝓘(ℝ, F) f z.1) = z.2)
    (hcoords : MDifferentiableAt (BundleModel I) 𝓘(ℝ, Phase F)
      (fun y : BundleSpace I M => (f y.1, p y)) z) :
    (theta (f z.1, p z)).comp (mfderiv (BundleModel I) 𝓘(ℝ, Phase F)
      (fun y : BundleSpace I M => (f y.1, p y)) z) = tautological I z := by
  let coords (y : BundleSpace I M) : Phase F := (f y.1, p y)
  let pr : BundleSpace I M → M := π (E →L[ℝ] ℝ) (Fiber I : M → Type _)
  let base := ContinuousLinearMap.fst ℝ F (F →L[ℝ] ℝ)
  have hp : MDifferentiableAt (BundleModel I) I pr z := Bundle.mdifferentiableAt_proj _
  have hb : MDifferentiableAt 𝓘(ℝ, Phase F) 𝓘(ℝ, F) base (coords z) :=
    base.differentiableAt.mdifferentiableAt
  have left := mfderiv_comp z hb hcoords
  have right := mfderiv_comp z hf hp
  have eq := left.symm.trans right
  have dbase : mfderiv 𝓘(ℝ, Phase F) 𝓘(ℝ, F) base (coords z) = base := by
    rw [mfderiv_eq_fderiv, base.fderiv]
    rfl
  rw [dbase] at eq
  apply ContinuousLinearMap.ext
  intro v
  change (p z) ((mfderiv (BundleModel I) 𝓘(ℝ, Phase F) coords z) v).1 = z.2 ((mfderiv (BundleModel I) I pr z) v)
  rw [← hcov]
  exact congrArg (p z) (congrArg (fun (L : TangentSpace (BundleModel I) z →L[ℝ] F) => L v) eq)

end Taghavi.Cotangent
