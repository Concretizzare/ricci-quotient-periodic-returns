/-
The proof of `integral_derivative_in_chart` adapts the chart calculation in
Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique.
Copyright (c) 2023 Winston Yin. Released under the Apache 2.0 license.
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! # Initial data in the time-rescaled Picard equation

On a fixed unit interval the integral equation for an autonomous field has the
form `u = c(x) + t • A(u)`. Here `c` embeds initial data as constant paths and
`A` is the path integral of the field. At time zero the partial derivative of
the residual with respect to the path is the identity. Smooth postcomposition
and bounded integration on the path space give joint differentiability. The
resulting rectangle transports through a boundaryless manifold chart to a
common family of intrinsic integral curves. -/

@[expose] public section

namespace Taghavi.LocalODE

open Filter
open scoped Topology ContDiff

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- The local implicit solution of the time-rescaled Picard equation is as
smooth in time and initial data as its path operator. Uniqueness holds for
every solution path sufficiently near the constant initial path. -/
theorem exists_contDiffAt_rescaled_picard {n : ℕ∞ω} (hn : n ≠ 0)
    (c : E →L[ℝ] B) (A : B → B) (x : E) (hA : ContDiffAt ℝ n A (c x)) :
    ∃ u : ℝ × E → B, u (0, x) = c x ∧ ContDiffAt ℝ n u (0, x) ∧
      (∀ᶠ p in 𝓝 ((0 : ℝ), x), u p = c p.2 + p.1 • A (u p)) ∧
      ∀ᶠ q in 𝓝 (((0 : ℝ), x), c x),
        q.2 = c q.1.2 + q.1.1 • A q.2 ↔ u q.1 = q.2 := by
  let q₀ : (ℝ × E) × B := ((0, x), c x)
  let G : (ℝ × E) × B → B := fun q => q.2 - (c q.1.2 + q.1.1 • A q.2)
  have hG : ContDiffAt ℝ n G q₀ := by
    exact contDiffAt_snd.sub ((c.contDiff.contDiffAt.comp q₀
      (contDiffAt_snd.comp q₀ contDiffAt_fst)).add
      ((contDiffAt_fst.comp q₀ contDiffAt_fst).smul (hA.comp q₀ contDiffAt_snd)))
  have partialDeriv :
      (fderiv ℝ G q₀).comp (.inr ℝ (ℝ × E) B) = ContinuousLinearMap.id ℝ B := by
    have h := (hG.differentiableAt hn).hasFDerivAt.comp (c x)
      (hasFDerivAt_prodMk_right ((0 : ℝ), x) (c x))
    have h' : HasFDerivAt (fun b : B => b - c x)
        ((fderiv ℝ G q₀).comp (.inr ℝ (ℝ × E) B)) (c x) := by
      simpa [G, q₀, Function.comp_def] using h
    exact h'.unique ((hasFDerivAt_id (c x)).sub_const (c x))
  have inv : ((fderiv ℝ G q₀).comp (.inr ℝ (ℝ × E) B)).IsInvertible := by
    rw [partialDeriv]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ B)
  refine ⟨hG.implicitFunction hn inv, hG.implicitFunction_apply_self hn inv,
    hG.contDiffAt_implicitFunction hn inv, ?_, ?_⟩
  · simpa [G, q₀, sub_eq_zero] using hG.eventually_apply_implicitFunction hn inv
  · simpa [G, q₀, sub_eq_zero] using hG.eventually_apply_eq_iff_implicitFunction hn inv

section Superposition

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Apply a continuous family of linear maps pointwise to a continuous path. -/
private noncomputable def pointwiseApply :
    C(K, Y →L[ℝ] Z) →L[ℝ] C(K, Y) →L[ℝ] C(K, Z) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (a : C(K, Y →L[ℝ] Z)) (v : C(K, Y)) =>
      (⟨fun k => a k (v k), a.continuous.clm_apply v.continuous⟩ : C(K, Z)))
      (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp))
    1 (fun a v => (ContinuousMap.norm_le _ (by positivity)).2 (fun k => by
      change ‖a k (v k)‖ ≤ _
      simpa using (a k).le_opNorm (v k) |>.trans
        (mul_le_mul (a.norm_coe_le_norm k) (v.norm_coe_le_norm k)
          (norm_nonneg _) (norm_nonneg _))))

/-- Derivative of postcomposition on a compact parameter space carrying the uniform norm. -/
private theorem postcomp_hasFDerivAt {f : Y → Z} (hf : ContDiff ℝ 1 f) (u : C(K, Y)) :
    HasFDerivAt (ContinuousMap.comp (⟨f, hf.continuous⟩ : C(Y, Z)))
      (pointwiseApply ((⟨fderiv ℝ f, hf.continuous_fderiv one_ne_zero⟩ :
        C(Y, Y →L[ℝ] Z)).comp u)) u := by
  let d : C(Y, Y →L[ℝ] Z) := ⟨fderiv ℝ f, hf.continuous_fderiv one_ne_zero⟩
  have hu : Continuous (fun b : Y =>
      d.comp (u + ContinuousLinearMap.const (R := ℝ) K b)) :=
    (ContinuousMap.continuous_postcomp d).comp
      (continuous_const.add (ContinuousLinearMap.const (R := ℝ) K).continuous)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have around : ∀ᶠ b : Y in 𝓝 0,
      ‖d.comp (u + ContinuousLinearMap.const (R := ℝ) K b) - d.comp u‖ < ε := by
    have hsub : Continuous (fun b : Y =>
        d.comp (u + ContinuousLinearMap.const (R := ℝ) K b) - d.comp u) :=
      hu.sub continuous_const
    have hbase := Continuous.norm (E := C(K, Y →L[ℝ] Z)) hsub
    exact hbase.continuousAt.eventually_lt (continuousAt_const (y := ε))
      (by simpa only [map_zero, add_zero, sub_self, norm_zero (E := C(K, Y →L[ℝ] Z))] using hε)
  obtain ⟨δ, hδ, uniform⟩ := Metric.eventually_nhds_iff.mp around
  filter_upwards [Metric.ball_mem_nhds u hδ] with v hv
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun k => ?_
  have hdist : ‖v k - u k‖ < δ := ((v-u).norm_coe_le_norm k).trans_lt
    (show ‖v-u‖ < δ by simpa [Metric.mem_ball, dist_eq_norm] using hv)
  change ‖f (v k) - f (u k) - fderiv ℝ f (u k) (v k - u k)‖ ≤ ε * ‖v - u‖
  refine ((convex_ball (u k) δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf.differentiable one_ne_zero z) (fun z hz => ?_)
    (Metric.mem_ball_self hδ) (by simpa [Metric.mem_ball, dist_eq_norm] using hdist)).trans
      (mul_le_mul_of_nonneg_left ((v-u).norm_coe_le_norm k) hε.le)
  have hb := uniform (y := z - u k) (by simpa [dist_eq_norm] using hz)
  have hnorm := (d.comp (u + ContinuousLinearMap.const (R := ℝ) K (z-u k)) -
    d.comp u).norm_coe_le_norm k
  have hb' := hnorm.trans hb.le
  change ‖fderiv ℝ f (u k + (z - u k)) - fderiv ℝ f (u k)‖ ≤ ε at hb'
  simpa [add_sub_cancel] using hb'

/-- Smooth postcomposition on continuous paths with the uniform norm. -/
theorem contDiff_postcomp {Y Z : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (n : ℕ) {f : Y → Z} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (ContinuousMap.comp (⟨f, hf.continuous⟩ : C(Y, Z)) : C(K, Y) → C(K, Z)) := by
  induction n generalizing Z with
  | zero => exact contDiff_zero.mpr (ContinuousMap.continuous_postcomp _)
  | succ n ih =>
    have hf₁ : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    have hd := fun u : C(K, Y) => postcomp_hasFDerivAt hf₁ u
    change ContDiff ℝ ((n : ℕ∞ω) + 1)
      (ContinuousMap.comp (⟨f, hf₁.continuous⟩ : C(Y, Z)) : C(K, Y) → C(K, Z))
    rw [contDiff_succ_iff_fderiv]
    have hfn := (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ ((n : ℕ∞ω) + 1) f from hf)).2.2
    refine ⟨fun u => (hd u).differentiableAt, by simp, ?_⟩
    have eq : fderiv ℝ (ContinuousMap.comp (⟨f, hf₁.continuous⟩ : C(Y, Z)) : C(K, Y) → C(K, Z)) =
        fun u => pointwiseApply
          ((⟨fderiv ℝ f, hf₁.continuous_fderiv one_ne_zero⟩ : C(Y, Y →L[ℝ] Z)).comp u) :=
      funext fun u => (hd u).fderiv
    rw [eq]
    exact pointwiseApply.contDiff.comp (ih hfn)

end Superposition

section Picard

open Set MeasureTheory
open scoped unitInterval

/-- Extend a path on the unit interval by its endpoint values. -/
noncomputable def extendPath (v : C(unitInterval, E)) : C(ℝ, E) :=
  v.comp ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩

/-- Integration from zero to the current time is a bounded linear operator in
the uniform norm on paths on the unit interval. -/
noncomputable def primitive : C(unitInterval, E) →L[ℝ] C(unitInterval, E) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun s => ∫ r in (0 : ℝ)..(s : ℝ), extendPath v r,
        (intervalIntegral.continuous_primitive
          (fun _ _ => (extendPath v).continuous.intervalIntegrable ..) 0).comp continuous_subtype_val⟩
      map_add' := fun v w => by
        ext s
        exact intervalIntegral.integral_add ((extendPath v).continuous.intervalIntegrable ..)
          ((extendPath w).continuous.intervalIntegrable ..)
      map_smul' := fun a v => by
        ext s
        exact intervalIntegral.integral_smul a (extendPath v) }
    1 (fun v => (ContinuousMap.norm_le _ (by positivity)).2 fun s => by
      change ‖∫ r in (0 : ℝ)..(s : ℝ), extendPath v r‖ ≤ 1 * ‖v‖
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := (s : ℝ)) (f := extendPath v)
        (fun r _ => v.norm_coe_le_norm (projIcc 0 1 zero_le_one r))
      rw [sub_zero, abs_of_nonneg s.2.1] at h
      simpa using h.trans (mul_le_of_le_one_right (norm_nonneg _) s.2.2))

/-- The actual Picard integral equation has a jointly smooth solution near
zero time, with the spatial variable ranging over a Banach space. -/
theorem exists_smooth_picard_paths {X : E → E} {n : ℕ} (hn : 0 < n)
    (hX : ContDiff ℝ n X) (x : E) :
    ∃ u : ℝ × E → C(unitInterval, E), u (0, x) = ContinuousMap.const _ x ∧
      ContDiffAt ℝ n u (0, x) ∧
      (∀ᶠ p in 𝓝 ((0 : ℝ), x), ∀ s : unitInterval,
        u p s = p.2 + p.1 • ∫ r in (0 : ℝ)..(s : ℝ), X (extendPath (u p) r)) ∧
      ∀ᶠ q in 𝓝 (((0 : ℝ), x), ContinuousMap.const unitInterval x),
        (∀ s : unitInterval, q.2 s =
          q.1.2 + q.1.1 • ∫ r in (0 : ℝ)..(s : ℝ), X (extendPath q.2 r)) ↔
            u q.1 = q.2 := by
  let c : E →L[ℝ] C(unitInterval,E) := ContinuousLinearMap.const ℝ unitInterval
  let A : C(unitInterval,E) → C(unitInterval,E) :=
    fun v => primitive ((⟨X,hX.continuous⟩ : C(E,E)).comp v)
  have hA : ContDiff ℝ n A :=
    (primitive (E := E)).contDiff.comp (contDiff_postcomp (K := unitInterval) n hX)
  obtain ⟨u,hu,hc,hp,he⟩ :=
    exists_contDiffAt_rescaled_picard (n := n) (by exact_mod_cast hn.ne') c A x hA.contDiffAt
  refine ⟨u,hu,hc,?_,?_⟩
  · filter_upwards [hp] with p h s
    exact congrArg (fun v : C(unitInterval,E) => v s) h
  · filter_upwards [he] with q h
    rw [← h]
    exact ⟨fun e => ContinuousMap.ext e, fun e s => congrArg (fun v : C(unitInterval,E) => v s) e⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Shrinking any displacement in time towards zero preserves an entire
sufficiently small product neighborhood. -/
private theorem eventually_scaled_time (x : E) {P : ℝ × E → Prop}
    (h : ∀ᶠ p in 𝓝 ((0 : ℝ), x), P p) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), x), ∀ r : unitInterval, P ((r : ℝ) * p.1, p.2) := by
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds ((0 : ℝ),x) hδ] with p hp r
  apply hb
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
  rw [Prod.dist_eq, max_lt_iff]
  refine ⟨?_,hp.2⟩
  simp only [Real.dist_eq, sub_zero] at hp ⊢
  rw [abs_mul, abs_of_nonneg r.2.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) r.2.2).trans_lt hp.1

/-- The fixed-time variational conclusion for an existing local ODE. Joint
continuity at the initial point, the initial condition, and the ordinary ODE
in time imply joint differentiability of every order available for the field. -/
theorem contDiffAt_flow_of_ode {X : E → E} {n : ℕ} (hn : 0 < n)
    (hX : ContDiff ℝ n X) (x : E) {φ : ℝ × E → E}
    (hcont : ContinuousAt φ (0,x)) (hinit : ∀ᶠ y in 𝓝 x, φ (0,y) = y)
    (hode : ∀ᶠ p in 𝓝 ((0:ℝ),x),
      HasDerivAt (fun s => φ (s,p.2)) (X (φ p)) p.1) :
    ContDiffAt ℝ n φ (0,x) := by
  obtain ⟨u,_,hu,_,unique⟩ := exists_smooth_picard_paths hn hX x
  let point := ((0 : ℝ), x)
  let c := ContinuousMap.const unitInterval x
  have hc : φ point = x := hinit.self_of_nhds
  obtain ⟨δ,hδ,hunique⟩ := Metric.eventually_nhds_iff.mp unique
  have near : ∀ᶠ p in 𝓝 point, dist (φ p) x < δ := by
    rw [← hc]
    exact hcont (Metric.ball_mem_nhds _ hδ)
  have initial : ∀ᶠ p in 𝓝 point, φ (0,p.2) = p.2 :=
    (continuous_snd.tendsto point).eventually hinit
  have he : ContDiffAt ℝ n (fun p => u p 1) point :=
    by
      let ev : C(unitInterval,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ 1
      exact (ev.contDiff.contDiffAt.comp point hu)
  apply he.congr_of_eventuallyEq
  filter_upwards [eventually_scaled_time x hode, eventually_scaled_time x near,
    Metric.ball_mem_nhds point hδ, initial] with p hp hnear hδp hx
  let γ : ℝ → E := fun r => φ (r * p.1, p.2)
  have d (r : ℝ) (hr : r ∈ Icc 0 1) : HasDerivAt γ (p.1 • X (γ r)) r := by
    simpa [γ,Function.comp_def] using (hp ⟨r,hr⟩).scomp r ((hasDerivAt_id r).mul_const p.1)
  have hγ : ContinuousOn γ (Icc 0 1) := fun r hr => (d r hr).continuousAt.continuousWithinAt
  let v : C(unitInterval,E) := ⟨fun r => γ r, continuousOn_iff_continuous_domRestrict.mp hγ⟩
  have hv : dist v c < δ := (ContinuousMap.dist_lt_iff hδ).mpr hnear
  have hpair : dist (p,v) (point,c) < δ := by
    rw [Prod.dist_eq, max_lt_iff]; exact ⟨hδp,hv⟩
  have integral (s : unitInterval) : v s = p.2 + p.1 • ∫ r in (0:ℝ)..(s:ℝ), X (extendPath v r) := by
    let f : ℝ → E := fun r => p.1 • X (extendPath v r)
    have hf : Continuous f := (hX.continuous.comp (extendPath v).continuous).const_smul _
    have deriv : ∀ r ∈ uIcc 0 (s:ℝ), HasDerivAt γ (f r) r := by
      intro r hr
      rw [uIcc_of_le s.2.1] at hr
      have hr' : r ∈ Icc (0:ℝ) 1 := ⟨hr.1,hr.2.trans s.2.2⟩
      change HasDerivAt γ (p.1 • X (γ (projIcc 0 1 zero_le_one r))) r
      rw [projIcc_of_mem _ hr']
      exact d r hr'
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt deriv (hf.intervalIntegrable ..)
    have h₀ : γ 0 = p.2 := by simpa [γ] using hx
    rw [h₀] at h
    change γ s = _
    rw [← intervalIntegral.integral_smul]
    exact (eq_add_of_sub_eq' h.symm)
  have hs : u p = v := (hunique hpair).mp integral
  have endpoint := congrArg (fun w : C(unitInterval,E) => w 1) hs
  change u p 1 = φ ((1 : ℝ) * p.1,p.2) at endpoint
  simpa using endpoint.symm

omit [CompleteSpace E] in
/-- Localize a finite-order smooth field without changing its germ at the
centre of a finite-dimensional chart. -/
private theorem field_extension [FiniteDimensional ℝ E] {X : E → E} {n : ℕ} {x : E}
    (hX : ContDiffAt ℝ n X x) : ∃ Y : E → E, ContDiff ℝ n Y ∧ X =ᶠ[𝓝 x] Y := by
  obtain ⟨r,hr,reg⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hX.eventually (by simp))
  let inner := Metric.closedBall x (r/2)
  have hin : inner ⊆ Metric.ball x r := Metric.closedBall_subset_ball (half_lt_self hr)
  obtain ⟨b,hb,_,hsupp,hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (n : ℕ∞))
    Metric.isOpen_ball Metric.isClosed_closedBall hin
  refine ⟨fun y => b y • X y, contDiff_iff_contDiffAt.mpr (fun y => ?_), ?_⟩
  · by_cases hy : y ∈ tsupport b
    · have hball : y ∈ Metric.closedBall x r := by
        simpa [tsupport, hsupp, closure_ball x hr.ne'] using hy
      exact hb.contDiffAt.smul (reg hball)
    · apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [show b z = 0 from hz]
  · filter_upwards [Metric.closedBall_mem_nhds x (half_pos hr)] with y hy
    simp [(hone y).mp hy]

/-- An existing local solution of a finite-dimensional coordinate ODE is
jointly smooth near its initial surface if the vector field is smooth there. -/
theorem contDiffAt_local_flow [FiniteDimensional ℝ E] {X : E → E} {n : ℕ} (hn : 0 < n)
    {x : E} (hX : ContDiffAt ℝ n X x) {φ : ℝ × E → E}
    (hcont : ContinuousAt φ (0,x)) (hinit : ∀ᶠ y in 𝓝 x, φ (0,y) = y)
    (hode : ∀ᶠ p in 𝓝 ((0:ℝ),x),
      HasDerivAt (fun s => φ (s,p.2)) (X (φ p)) p.1) :
    ContDiffAt ℝ n φ (0,x) := by
  obtain ⟨Y,hY,agree⟩ := field_extension hX
  apply contDiffAt_flow_of_ode hn hY x hcont hinit
  have h : Tendsto φ (𝓝 ((0:ℝ),x)) (𝓝 x) := by
    simpa only [hinit.self_of_nhds] using hcont.tendsto
  filter_upwards [hode,h.eventually agree] with p hp he
  simpa only [← he] using hp

/-- A smooth coordinate field gives a jointly smooth local solution for every
nearby initial point on a common open time interval. -/
theorem exists_local_flow [FiniteDimensional ℝ E] {X : E → E} {n : ℕ} (hn : 0 < n)
    {x : E} (hX : ContDiffAt ℝ n X x) :
    ∃ (t r : ℝ), 0 < t ∧ 0 < r ∧ ∃ φ : ℝ × E → E,
      ContDiffOn ℝ n φ (Set.Ioo (-t) t ×ˢ Metric.ball x r) ∧
        (∀ y ∈ Metric.ball x r, φ (0,y) = y) ∧
        ∀ p ∈ Set.Ioo (-t) t ×ˢ Metric.ball x r,
          HasDerivAt (fun s => φ (s,p.2)) (X (φ p)) p.1 := by
  have h1 : ContDiffAt ℝ 1 X x := hX.of_le (by exact_mod_cast hn)
  obtain ⟨ε,hε,a,r,L,K,hr,hpl⟩ := IsPicardLindelof.of_contDiffAt_one h1
  obtain ⟨ψ,hψ,hc⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  let φ : ℝ × E → E := fun p => ψ (p.2,p.1)
  have ht : Icc (0-ε) (0+ε) ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  have hxr : Metric.closedBall x (r:ℝ) ∈ 𝓝 x := Metric.closedBall_mem_nhds x (by exact_mod_cast hr)
  have cb : ContinuousAt ψ ((x,0) : E × ℝ) :=
    hc.continuousAt (prod_mem_nhds hxr ht)
  have cont : ContinuousAt φ (0,x) :=
    cb.comp_of_eq (continuous_swap.continuousAt (x := ((0:ℝ),x))) rfl
  have hi : ∀ᶠ y in 𝓝 x, φ (0,y) = y := by
    filter_upwards [hxr] with y hy
    exact (hψ y hy).1
  have ho : ∀ᶠ p in 𝓝 ((0:ℝ),x), HasDerivAt (fun s => φ (s,p.2)) (X (φ p)) p.1 := by
    have ti : Ioo (0-ε) (0+ε) ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [prod_mem_nhds ti hxr] with p hp
    exact ((hψ p.2 hp.2).2 p.1 (Ioo_subset_Icc_self hp.1)).hasDerivAt
      (Icc_mem_nhds hp.1.1 hp.1.2)
  have smooth := contDiffAt_local_flow hn hX cont hi ho
  have near : ∀ᶠ p in 𝓝 ((0:ℝ),x), ContDiffAt ℝ n φ p ∧ φ (0,p.2) = p.2 ∧
      HasDerivAt (fun s => φ (s,p.2)) (X (φ p)) p.1 :=
    (smooth.eventually (by simp)).and (((continuous_snd.tendsto ((0:ℝ),x)).eventually hi).and ho)
  obtain ⟨δ,hδ,hbox⟩ := Metric.eventually_nhds_iff.mp near
  have box (p : ℝ × E) (hp : p ∈ Ioo (-δ) δ ×ˢ Metric.ball x δ) :
      dist p ((0:ℝ),x) < δ := by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_lt]
    exact ⟨hp.1,hp.2⟩
  refine ⟨δ,δ,hδ,hδ,φ,fun p hp => (hbox (box p hp)).1.contDiffWithinAt,
    fun y hy => ?_,fun p hp => (hbox (box p hp)).2.2⟩
  exact (hbox (box (0,y) ⟨⟨neg_lt_zero.mpr hδ,hδ⟩,hy⟩)).2.1

/-- Local existence together with the flow composition law, for all times and
intermediate initial points remaining in the indicated time-state rectangle. -/
theorem exists_local_flow_with_composition [FiniteDimensional ℝ E] {X : E → E}
    {n : ℕ} (hn : 0 < n) {x : E} (hX : ContDiffAt ℝ n X x) :
    ∃ (τ r : ℝ), 0 < τ ∧ 0 < r ∧ ∃ φ : ℝ × E → E,
      ContDiffOn ℝ n φ (Ioo (-τ) τ ×ˢ Metric.ball x r) ∧
      (∀ y ∈ Metric.ball x r, φ (0,y) = y) ∧
      (∀ p ∈ Ioo (-τ) τ ×ˢ Metric.ball x r,
        HasDerivAt (fun s => φ (s,p.2)) (X (φ p)) p.1) ∧
      ∀ y ∈ Metric.ball x r, ∀ t ∈ Ioo (-τ) τ, φ (t,y) ∈ Metric.ball x r →
        ∀ s ∈ Ioo (-τ) τ, t+s ∈ Ioo (-τ) τ → φ (s,φ (t,y)) = φ (t+s,y) := by
  obtain ⟨T,R,hT,hR,φ,hs,hi,ho⟩ := exists_local_flow hn hX
  obtain ⟨K,S,hS,hlip⟩ := (hX.of_le (show (1:ℕ∞ω) ≤ n by exact_mod_cast hn)).exists_lipschitzOnWith
  have hdom : Ioo (-T) T ×ˢ Metric.ball x R ∈ 𝓝 ((0:ℝ),x) :=
    prod_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hT) hT) (Metric.ball_mem_nhds x hR)
  have hc := hs.continuousOn.continuousAt hdom
  have h₀ := hi x (Metric.mem_ball_self hR)
  have tend : Tendsto φ (𝓝 ((0:ℝ),x)) (𝓝 x) := by simpa only [h₀] using hc.tendsto
  have near : ∀ᶠ p in 𝓝 ((0:ℝ),x), p ∈ Ioo (-T) T ×ˢ Metric.ball x R ∧ φ p ∈ S :=
    Filter.Eventually.and hdom (tend hS)
  obtain ⟨δ,hδ,inside⟩ := Metric.eventually_nhds_iff.mp near
  let J := Ioo (-δ) δ
  let V := Metric.ball x δ
  have small {t : ℝ} {y : E} (ht : t ∈ J) (hy : y ∈ V) :
      (t ∈ Ioo (-T) T ∧ y ∈ Metric.ball x R) ∧ φ (t,y) ∈ S := by
    apply inside (y := (t,y))
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨ht,hy⟩
  have zero : (0:ℝ) ∈ J := ⟨neg_lt_zero.mpr hδ,hδ⟩
  refine ⟨δ,δ,hδ,hδ,φ,hs.mono (fun p hp => (small hp.1 hp.2).1),
    (fun y hy => hi y (small zero hy).1.2), (fun p hp => ho p (small hp.1 hp.2).1), ?_⟩
  intro y hy t ht hty s hs' hts
  let a := max (-δ) (-δ-t)
  let b := min δ (δ-t)
  have both {u : ℝ} : u ∈ Ioo a b ↔ u ∈ J ∧ t+u ∈ J := by
    simp only [a,b,J,mem_Ioo,max_lt_iff,lt_min_iff]
    constructor <;> rintro ⟨⟨_,_⟩,⟨_,_⟩⟩ <;> constructor <;> constructor <;> linarith
  apply ODE_solution_unique_of_mem_Ioo (v := fun _ => X) (s := fun _ => S)
    (fun _ _ => hlip) (t₀ := 0) (both.mpr ⟨zero,by simpa only [add_zero] using ht⟩)
    (f := fun u => φ (u,φ (t,y))) (g := fun u => φ (t+u,y)) _ _ _ (both.mpr ⟨hs',hts⟩)
  · intro u hu
    have h := small (both.mp hu).1 hty
    exact ⟨ho (u,φ (t,y)) h.1,h.2⟩
  · intro u hu
    have h := small (both.mp hu).2 hy
    exact ⟨(ho (t+u,y) h.1).comp_const_add t u,h.2⟩
  · simpa using hi (φ (t,y)) (small zero hty).1.2

end Picard

section Manifold

open Set Function
open scoped Manifold

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [I.Boundaryless]
  {v : (y : M) → TangentSpace I y}

omit [CompleteSpace E] in
set_option backward.isDefEq.respectTransparency false in
/-- Convert an ordinary coordinate derivative back to the intrinsic tangent
vector by the inverse chart. -/
private theorem integral_derivative_in_chart (x : M) {f : ℝ → E} {t : ℝ}
    (ht : f t ∈ (extChartAt I x).target) (h :
      HasDerivAt f (tangentCoordChange I ((extChartAt I x).symm (f t)) x
        ((extChartAt I x).symm (f t)) (v ((extChartAt I x).symm (f t)))) t) :
    HasMFDerivAt 𝓘(ℝ,ℝ) I ((extChartAt I x).symm ∘ f) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v ((extChartAt I x).symm (f t)))) := by
  let z := (extChartAt I x).symm (f t)
  have ha := (extChartAt I x).map_target ht
  have hb := mem_extChartAt_source (I := I) z
  refine ⟨(continuousAt_extChartAt_symm'' ht).comp h.continuousAt,
    HasDerivWithinAt.hasFDerivWithinAt ?_⟩
  simp only [mfld_simps, hasDerivWithinAt_univ]
  change HasDerivAt ((extChartAt I z ∘ (extChartAt I x).symm) ∘ f) (v z) t
  rw [← tangentCoordChange_self (I := I) (x := z) (z := z) (v := v z) hb,
    ← tangentCoordChange_comp (x := x) ⟨⟨hb,ha⟩,hb⟩]
  apply HasFDerivAt.comp_hasDerivAt _ _ h
  apply HasFDerivWithinAt.hasFDerivAt (s := range I) _ (by simp [I.range_eq_univ])
  rw [← (extChartAt I x).right_inv ht]
  exact hasFDerivWithinAt_tangentCoordChange ⟨ha,hb⟩

set_option backward.isDefEq.respectTransparency false in
/-- A common manifold neighborhood of initial conditions with a jointly
smooth family of genuine integral curves on a single open time interval. -/
theorem exists_manifold_flow_box [FiniteDimensional ℝ E] {n : ℕ} [IsManifold I n M]
    (hn : 0 < n) {x : M}
    (hv : ContMDiffAt I I.tangent n (fun y => (⟨y,v y⟩ : TangentBundle I M)) x) :
    ∃ ε > (0:ℝ), ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ Γ : ℝ × M → M,
      ContMDiffOn ((𝓘(ℝ,ℝ)).prod I) I n Γ (Ioo (-ε) ε ×ˢ U) ∧
      ∀ y ∈ U, Γ (0,y) = y ∧ IsMIntegralCurveOn (fun t => Γ (t,y)) v (Ioo (-ε) ε) := by
  let c := extChartAt I x
  let X (z : E) := tangentCoordChange I (c.symm z) x (c.symm z) (v (c.symm z))
  have hX : ContDiffAt ℝ n X (c x) := by
    rw [contMDiffAt_iff] at hv
    exact (hv.2.contDiffAt (by simp [I.range_eq_univ])).snd
  obtain ⟨T,R,hT,hR,φ,hs,hi,ho⟩ := exists_local_flow hn hX
  have hd : Ioo (-T) T ×ˢ Metric.ball (c x) R ∈ 𝓝 ((0:ℝ),c x) :=
    prod_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hT) hT) (Metric.ball_mem_nhds _ hR)
  have h₀ := hi (c x) (Metric.mem_ball_self hR)
  have target : c.target ∈ 𝓝 (φ (0,c x)) := h₀.symm ▸
    (isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)
  have good : ∀ᶠ p in 𝓝 ((0:ℝ),c x), p ∈ Ioo (-T) T ×ˢ Metric.ball (c x) R ∧
      φ p ∈ c.target := Filter.Eventually.and hd ((hs.continuousOn.continuousAt hd) target)
  obtain ⟨δ,hδ,sub⟩ := Metric.eventually_nhds_iff.mp good
  let U := c.source ∩ c ⁻¹' Metric.ball (c x) δ
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem ((isOpen_extChartAt_source (I := I) x).mem_nhds hy.1)
      ((continuousAt_extChartAt' hy.1) (Metric.isOpen_ball.mem_nhds hy.2))
  have sub' {t : ℝ} {y : M} (ht : t ∈ Ioo (-δ) δ) (hy : y ∈ U) :
      ((t,c y) ∈ Ioo (-T) T ×ˢ Metric.ball (c x) R) ∧ φ (t,c y) ∈ c.target := by
    apply sub (y := (t,c y))
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_lt]
    exact ⟨ht,hy.2⟩
  let Γ (p : ℝ × M) := c.symm (φ (p.1,c p.2))
  refine ⟨δ,hδ,U,hU,⟨mem_extChartAt_source x,Metric.mem_ball_self hδ⟩,Γ,?_,?_⟩
  · intro p hp
    have goodp := sub' hp.1 hp.2
    have hchart : p.2 ∈ (chartAt H x).source := by
      simpa only [c, extChartAt_source] using hp.2.1
    have hin : ContMDiffAt ((𝓘(ℝ,ℝ)).prod I) 𝓘(ℝ,ℝ × E) n
        (fun q : ℝ × M => (q.1,c q.2)) p :=
      contMDiffAt_fst.prodMk_space ((contMDiffAt_extChartAt' hchart).comp p contMDiffAt_snd)
    have hout := ((contMDiffOn_extChartAt_symm (I := I) (n := (n : ℕ∞ω)) x)
      (φ (p.1,c p.2)) goodp.2).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds goodp.2)
    have hmid := (hs (p.1,c p.2) goodp.1).contDiffAt
      ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds goodp.1)
    exact (hout.comp p (hmid.contMDiffAt.comp p hin)).contMDiffWithinAt
  · intro y hy
    constructor
    · change c.symm (φ (0,c y)) = y
      rw [hi (c y) (sub' ⟨neg_lt_zero.mpr hδ,hδ⟩ hy).1.2,c.left_inv hy.1]
    · intro t ht
      have h := sub' ht hy
      exact (integral_derivative_in_chart x h.2 (ho (t,c y) h.1)).hasMFDerivWithinAt

end Manifold

end Taghavi.LocalODE
