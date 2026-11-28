module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.LinearCombination

/-! Rigidity of the Rayleigh quotient on a punctured real vector bundle. -/

@[expose] public section
noncomputable section
open Filter Bundle
open scoped Topology

namespace Taghavi.RicciRigidity

/-- The second symmetric difference of a quadratic form is independent of the centre. -/
private theorem second_difference {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (u v : V) (s : ℝ) :
    B (u + s • v) (u + s • v) + B (u - s • v) (u - s • v) - 2 * B u u =
      2 * s ^ 2 * B v v := by
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Equality of the two quadratic forms in a neighbourhood of just one vector
already determines their full symmetric bilinear forms. -/
theorem eq_from_neighborhood {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A G : LinearMap.BilinForm ℝ V} (hA : A.IsSymm) (hG : G.IsSymm) {c : ℝ} {u : V}
    (h : ∀ᶠ y in 𝓝 u, A y y = c * G y y) : A = c • G := by
  apply LinearMap.BilinForm.ext_of_isSymm hA (hG.smul c)
  intro v
  have hp : Tendsto (fun s : ℝ => u + s • v) (𝓝 0) (𝓝 u) := by
    simpa [ContinuousAt] using (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      (x := (0 : ℝ)) (f := fun s : ℝ => u + s • v)
  have hm : Tendsto (fun s : ℝ => u - s • v) (𝓝 0) (𝓝 u) := by
    simpa [ContinuousAt] using (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt
      (x := (0 : ℝ)) (f := fun s : ℝ => u - s • v)
  obtain ⟨s, hs, ep, em⟩ : ∃ s : ℝ, 0 < s ∧
      A (u + s • v) (u + s • v) = c * G (u + s • v) (u + s • v) ∧
      A (u - s • v) (u - s • v) = c * G (u - s • v) (u - s • v) := by
    apply Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ))
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)),
      (hp.eventually h).filter_mono nhdsWithin_le_nhds,
      (hm.eventually h).filter_mono nhdsWithin_le_nhds] with s hs ep em
    exact ⟨hs,ep,em⟩
  have e : (2 * s ^ 2) * (A v v - c * G v v) = 0 := by
    linear_combination -(second_difference A u v s) + c * (second_difference G u v s) +
      ep + em - 2 * h.self_of_nhds
  change A v v = c * G v v
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by positivity))

section Bundle

variable {M F : Type*} [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E : M → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
variable [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
variable [T2Space (TotalSpace F E)]

/-- The nonzero vectors form an open part of the total space. -/
theorem isOpen_nonzero : IsOpen {p : TotalSpace F E | p.2 ≠ 0} := by
  have h := isOpen_ne_fun (continuous_id (X := TotalSpace F E))
    ((Bundle.Trivialization.continuous_zeroSection ℝ (F := F) (E := E)).comp
      (FiberBundle.continuous_proj F E))
  convert h using 1
  ext p
  rcases p with ⟨x, v⟩
  simp [Bundle.zeroSection]

/-- On a connected base, local constancy of a Rayleigh quotient off the
zero section forces a single scalar for the entire symmetric tensor.
The fibers can have dimension one and the bundle need not be trivial. -/
theorem proportional_of_locally_constant [PreconnectedSpace M] [∀ x, Nontrivial (E x)]
    (A G : ∀ x, LinearMap.BilinForm ℝ (E x)) (hA : ∀ x, (A x).IsSymm)
    (hG : ∀ x, (G x).IsSymm) (pos : ∀ x (v : E x), v ≠ 0 → 0 < G x v v)
    (h : ∀ p : TotalSpace F E, p.2 ≠ 0 → ∀ᶠ z in 𝓝 p,
      (A z.1 z.2 z.2)/(G z.1 z.2 z.2) = (A p.1 p.2 p.2)/(G p.1 p.2 p.2)) :
    ∃ c : ℝ, ∀ x, A x = c • G x := by
  classical
  choose v hv using fun x : M => exists_ne (0 : E x)
  let c (x : M) := A x (v x) (v x) / G x (v x) (v x)
  have eqn (x : M) : A x = c x • G x := by
    apply eq_from_neighborhood (u := v x) (hA x) (hG x)
    have pull := (FiberBundle.continuous_totalSpaceMk F E x).continuousAt
      (x := v x) |>.tendsto
    filter_upwards [pull.eventually (h ⟨x, v x⟩ (hv x)), eventually_ne_nhds (hv x)] with w hw hw0
    exact (div_eq_iff (pos x w hw0).ne').mp hw
  have quotient (p : TotalSpace F E) (hp : p.2 ≠ 0) :
      A p.1 p.2 p.2 / G p.1 p.2 p.2 = c p.1 := by
    rw [eqn p.1]
    exact mul_div_cancel_right₀ _ (pos _ _ hp).ne'
  have lc : IsLocallyConstant c := by
    apply (IsLocallyConstant.iff_eventually_eq c).2
    intro x
    let p : TotalSpace F E := ⟨x, v x⟩
    rw [← FiberBundle.map_proj_nhds F p]
    change ∀ᶠ z in 𝓝 p, c z.1 = c x
    have op := (isOpen_nonzero (F := F) (E := E)).mem_nhds (x := p) (hv x)
    filter_upwards [h p (hv x), op] with z he hzn
    exact (quotient z hzn).symm.trans (he.trans (quotient p (hv x)))
  obtain ⟨k, hk⟩ := lc.exists_eq_const
  exact ⟨k, fun x => (eqn x).trans (by rw [hk]; rfl)⟩

/-- Equivalence on the punctured bundle itself. The right-hand side is the
Einstein equation when the given bilinear form is the Ricci tensor. -/
theorem rayleigh_locally_constant_iff [PreconnectedSpace M] [∀ x, Nontrivial (E x)]
    (A G : ∀ x, LinearMap.BilinForm ℝ (E x)) (hA : ∀ x, (A x).IsSymm)
    (hG : ∀ x, (G x).IsSymm) (pos : ∀ x (v : E x), v ≠ 0 → 0 < G x v v) :
    IsLocallyConstant (fun z : {p : TotalSpace F E // p.2 ≠ 0} =>
      A z.val.1 z.val.2 z.val.2 / G z.val.1 z.val.2 z.val.2) ↔
      ∃ c : ℝ, ∀ x, A x = c • G x := by
  constructor
  · intro lc
    apply proportional_of_locally_constant (F := F) A G hA hG pos
    intro p hp
    rw [← map_nhds_subtype_coe_eq_nhds (p := fun q : TotalSpace F E => q.2 ≠ 0) (x := p) hp ((isOpen_nonzero (F := F) (E := E)).mem_nhds hp)]
    exact lc.eventually_eq ⟨p,hp⟩
  · rintro ⟨c, he⟩
    have value (z : {p : TotalSpace F E // p.2 ≠ 0}) :
        A z.val.1 z.val.2 z.val.2 / G z.val.1 z.val.2 z.val.2 = c := by
      rw [he z.val.1]
      exact mul_div_cancel_right₀ _ (pos _ _ z.property).ne'
    exact (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
      Eventually.of_forall fun y => (value y).trans (value x).symm

end Bundle

section InnerProduct
variable {M F : Type*} [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E : M → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
variable [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
variable [T2Space (TotalSpace F E)] [PreconnectedSpace M] [∀ x, Nontrivial (E x)]

/-- The denominator is the squared Riemannian norm on every nonzero fiber. -/
theorem norm_quotient_locally_constant_iff (A : ∀ x, LinearMap.BilinForm ℝ (E x))
    (hA : ∀ x, (A x).IsSymm) :
    IsLocallyConstant (fun z : {p : TotalSpace F E // p.2 ≠ 0} =>
      A z.val.1 z.val.2 z.val.2 / ‖z.val.2‖^2) ↔
      ∃ c : ℝ, ∀ x, A x = c • innerₗ (E x) := by
  simpa only [innerₗ_apply_apply, real_inner_self_eq_norm_sq] using
    (rayleigh_locally_constant_iff (F := F) A (fun x => innerₗ (E x)) hA
      (fun _ => ⟨fun x y => real_inner_comm _ _⟩)
      (fun _ _ h => real_inner_self_pos.mpr h))

end InnerProduct
end Taghavi.RicciRigidity
