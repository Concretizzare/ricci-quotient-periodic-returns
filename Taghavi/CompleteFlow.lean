module

public import Taghavi.SmoothLocalFlow
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Joint regularity for complete trajectories

The time group law propagates joint manifold smoothness near the zero-time slice
along each individual trajectory. Uniform existence times over the whole phase
space are unnecessary. Uniqueness identifies local integral-curve families with
complete solutions through the same initial states.
-/

@[expose] public section
noncomputable section
namespace Taghavi.CompleteFlow
open Function Set Filter
open scoped Manifold Topology ContDiff

variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
  (I : ModelWithCorners ℝ E K) [TopologicalSpace M] [ChartedSpace K M] {n : ℕ∞ω}

/-- Joint `Cⁿ` regularity near the identity slice of an action of time implies
joint `Cⁿ` regularity at every time. The action need not initially be continuous. -/
theorem contMDiff_of_near_zero (φ : ℝ → M → M)
    (atZero : ∀ x, φ 0 x = x) (add : ∀ a b x, φ (a + b) x = φ a (φ b x))
    (smooth : ∀ x : M, ∀ᶠ p in 𝓝 ((0 : ℝ), x),
      ContMDiffAt ((𝓘(ℝ, ℝ)).prod I) I n (uncurry φ) p) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod I) I n (uncurry φ) := by
  have start (x : M) := mem_of_mem_nhds (smooth x)
  have orbit (t : ℝ) (x : M) : ContinuousAt (fun a => φ a x) t := by
    have u := (start (φ t x)).curry_left.continuousAt
    have v : ContinuousAt (fun a : ℝ => a - t) t := continuousAt_id.sub continuousAt_const
    have h := u.comp_of_eq v (sub_self t)
    simpa only [Function.comp_def, ← add, sub_add_cancel] using h
  have slice (t : ℝ) (x : M) : ContMDiffAt I I n (φ t) x := by
    let A (s : ℝ) := ContMDiffAt I I n (φ s) x
    have step (a b : ℝ) (forward : ContMDiffAt I I n (φ (b - a)) (φ a x)) : A a → A b := by
      intro ha
      simpa only [A, Function.comp_def, ← add, sub_add_cancel] using forward.comp x ha
    have localA : IsLocallyConstant A := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro a
      have fwd : Tendsto (fun b : ℝ => (b - a, φ a x)) (𝓝 a) (𝓝 (0, φ a x)) := by
        simpa using (((continuousAt_id (x := a)).sub (continuousAt_const (y := a))).prodMk
          (continuousAt_const (y := φ a x))).tendsto
      have back : Tendsto (fun b : ℝ => (a - b, φ b x)) (𝓝 a) (𝓝 (0, φ a x)) := by
        simpa using (((continuousAt_const (y := a)).sub continuousAt_id).prodMk (orbit a x)).tendsto
      filter_upwards [fwd.eventually (smooth (φ a x)), back.eventually (smooth (φ a x))] with b hf hb
      exact propext ⟨step b a hb.curry_right, step a b hf.curry_right⟩
    have hz : A 0 := by
      change ContMDiffAt I I n (φ 0) x
      have eq : φ 0 = id := funext atZero
      rw [eq]
      exact contMDiffAt_id
    exact Eq.mp (localA.apply_eq_of_preconnectedSpace 0 t) hz
  rintro ⟨t, x⟩
  have h₁ : ContMDiffAt ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) n (fun p : ℝ × M => p.1 - t) (t, x) := by
    have u : ContDiff ℝ n (fun a : ℝ => a - t) := contDiff_id.sub contDiff_const
    exact u.contMDiff.contMDiffAt.comp (t, x) contMDiffAt_fst
  have h₂ := (slice t x).comp (t, x) (contMDiffAt_snd (I := 𝓘(ℝ, ℝ)))
  have h := (start (φ t x)).comp_of_eq (h₁.prodMk h₂) (Prod.ext (sub_self _) rfl)
  simpa only [Function.comp_def, Function.uncurry_def, ← add, sub_add_cancel] using h

variable [IsManifold I 1 M] [T2Space M] [BoundarylessManifold I M]

/-- Complete integral curves of an autonomous `C¹` vector field form an action.
Local smooth families on time-state rectangles make the action jointly `Cⁿ`.
The uniqueness theorems compare actual curves for an entire common interval. -/
theorem exists_contMDiff_flow_of_boxes (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    (complete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v)
    (boxes : ∀ x : M, ∃ ε : ℝ, 0 < ε ∧ ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ Γ : ℝ × M → M,
        ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) I n Γ (Ioo (-ε) ε ×ˢ U) ∧
        ∀ y ∈ U, Γ (0, y) = y ∧ IsMIntegralCurveOn (fun t => Γ (t, y)) v (Ioo (-ε) ε)) :
    ∃ φ : ℝ → M → M, ContMDiff ((𝓘(ℝ, ℝ)).prod I) I n (uncurry φ) ∧
      (∀ x, φ 0 x = x) ∧ (∀ a b x, φ (a + b) x = φ a (φ b x)) ∧
      (∀ x, IsMIntegralCurve (fun t => φ t x) v) := by
  choose γ h0 hcurve using complete
  let φ (t : ℝ) (x : M) := γ x t
  have add (a b : ℝ) (x : M) : φ (a + b) x = φ a (φ b x) := by
    have same := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv
      ((hcurve x).comp_add b) (hcurve (φ b x)) (by simpa [φ] using (h0 (γ x b)).symm)
    exact congrFun same a
  refine ⟨φ, contMDiff_of_near_zero I φ h0 add ?_, h0, add, hcurve⟩
  intro x
  obtain ⟨ε, hε, U, hU, hx, Γ, smooth, hΓ⟩ := boxes x
  have inTime : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hrect : IsOpen (Ioo (-ε) ε ×ˢ U) := isOpen_Ioo.prod hU
  have onRect : EqOn (uncurry φ) Γ (Ioo (-ε) ε ×ˢ U) := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless inTime hv
      ((hcurve y).isMIntegralCurveOn _) (hΓ y hy).2 ((h0 y).trans (hΓ y hy).1.symm) ht
  filter_upwards [hrect.mem_nhds (show ((0 : ℝ), x) ∈ Ioo (-ε) ε ×ˢ U from ⟨inTime, hx⟩)] with p hp
  exact (smooth.congr onRect).contMDiffAt (hrect.mem_nhds hp)

/-- Individual complete solutions of a `Cⁿ` autonomous field, `n ≥ 1`,
determine a jointly `Cⁿ` flow. Only the pointwise existence of solutions on the
whole real line is assumed, with no initial choice of a coherent family. -/
theorem exists_contMDiff_flow [I.Boundaryless] [FiniteDimensional ℝ E] {k : ℕ}
    [IsManifold I k M] (hk : 0 < k) (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent k (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    (complete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v) :
    ∃ φ : ℝ → M → M, ContMDiff ((𝓘(ℝ, ℝ)).prod I) I k (uncurry φ) ∧
      (∀ x, φ 0 x = x) ∧ (∀ a b x, φ (a + b) x = φ a (φ b x)) ∧
      (∀ x, IsMIntegralCurve (fun t => φ t x) v) := by
  exact exists_contMDiff_flow_of_boxes I v (hv.of_le (by exact_mod_cast hk)) complete
    (fun x => Taghavi.LocalODE.exists_manifold_flow_box hk (hv x))

end Taghavi.CompleteFlow
