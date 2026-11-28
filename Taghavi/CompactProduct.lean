module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Taghavi.Cotangent

/-! # Compact confinement for the round product in ambient coordinates

An ambient phase point is a pair `(q,p)` with `q` on the unit sphere and
`p ⟂ q`. The round metric identifies this tangent vector with a covector.
The product formula for Ricci gives the quotient `A / (A + B)`, where
`A` and `B` are the two squared speeds. -/

@[expose] public section

noncomputable section

namespace Taghavi.CompactProduct

open Set
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The total space of the tangent bundle of a unit sphere in ambient coordinates. -/
def OnSphere (z : E × E) : Prop :=
  ‖z.1‖ = 1 ∧ ⟪z.1, z.2⟫_ℝ = 0

/-- The equations obtained by differentiating the two sphere phase constraints. -/
def TangentAt (z w : E × E) : Prop :=
  ⟪z.1, w.1⟫_ℝ = 0 ∧ ⟪z.1, w.2⟫_ℝ + ⟪z.2, w.1⟫_ℝ = 0

def squaredSpeed (z : E × E) : ℝ := ‖z.2‖ ^ 2

def totalSpeed (z : (E × E) × (F × F)) : ℝ :=
  squaredSpeed z.1 + squaredSpeed z.2

/-- The cotangent-sphere product with the zero section removed. -/
def nonzeroPhase (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Set ((E × E) × (F × F)) :=
  {z | OnSphere z.1 ∧ OnSphere z.2 ∧ 0 < totalSpeed z}

def speedLevel (c : ℝ) : Set ((E × E) × (F × F)) :=
  ({z : E × E | OnSphere z} ×ˢ {z : F × F | OnSphere z}) ∩ {z | totalSpeed z = c}

private theorem isClosed_spherePhase : IsClosed {z : E × E | OnSphere z} := by
  have hnorm : Continuous (fun z : E × E => ‖z.1‖) := continuous_fst.norm
  have hinner : Continuous (fun z : E × E => ⟪z.1, z.2⟫_ℝ) := continuous_inner
  exact (isClosed_eq hnorm continuous_const).inter (isClosed_eq hinner continuous_const)

theorem isCompact_speedLevel [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (c : ℝ) :
    IsCompact (speedLevel (E := E) (F := F) c) := by
  have htotal : Continuous (totalSpeed : (E × E) × (F × F) → ℝ) := by
    unfold totalSpeed squaredSpeed
    exact (continuous_fst.snd.norm.pow 2).add (continuous_snd.snd.norm.pow 2)
  have closed : IsClosed (speedLevel (E := E) (F := F) c) :=
    (isClosed_spherePhase (E := E)).prod (isClosed_spherePhase (E := F)) |>.inter
      (isClosed_eq htotal continuous_const)
  refine (isCompact_closedBall
    (0 : (E × E) × (F × F)) (1 + |c|)).of_isClosed_subset closed ?_
  intro z hz
  obtain ⟨⟨⟨hq, _⟩, ⟨hk, _⟩⟩, hspeed⟩ := hz
  change ‖z.1.2‖ ^ 2 + ‖z.2.2‖ ^ 2 = c at hspeed
  rw [Metric.mem_closedBall, dist_zero_right]
  change max (max ‖z.1.1‖ ‖z.1.2‖) (max ‖z.2.1‖ ‖z.2.2‖) ≤ 1 + |c|
  rw [hq, hk, max_le_iff, max_le_iff, max_le_iff]
  have h : 1 ≤ 1 + |c| := by linarith [abs_nonneg c]
  refine ⟨⟨h, ?_⟩, h, ?_⟩ <;> nlinarith [le_abs_self c,
    sq_nonneg ‖z.1.2‖, sq_nonneg ‖z.2.2‖,
    sq_nonneg (‖z.1.2‖ - 1), sq_nonneg (‖z.2.2‖ - 1)]

def hamiltonian (z : (E × E) × (F × F)) : ℝ :=
  squaredSpeed z.1 / totalSpeed z

def ambientOmega (v w : E × E) : ℝ :=
  Cotangent.omega (v.1, innerSL ℝ v.2) (w.1, innerSL ℝ w.2)

@[simp] private theorem ambientOmega_apply (v w : E × E) :
    ambientOmega v w = ⟪w.2, v.1⟫_ℝ - ⟪v.2, w.1⟫_ℝ := rfl

def geodesicField (z : E × E) (rate : ℝ) : E × E :=
  (rate • z.2, -(rate * squaredSpeed z) • z.1)

private theorem geodesicField_tangent {z : E × E} (hz : OnSphere z) (rate : ℝ) :
    TangentAt z (geodesicField z rate) := by
  obtain ⟨hq, hp⟩ := hz
  constructor
  · simp [geodesicField, real_inner_smul_right, hp]
  · simp [geodesicField, real_inner_smul_right, hq, squaredSpeed]

def hamiltonianField (z : (E × E) × (F × F)) : (E × E) × (F × F) :=
  (geodesicField z.1 (2 * squaredSpeed z.2 / totalSpeed z ^ 2),
   geodesicField z.2 (-(2 * squaredSpeed z.1 / totalSpeed z ^ 2)))

theorem hamiltonianField_tangent {z : (E × E) × (F × F)} (hz : z ∈ nonzeroPhase E F) :
    TangentAt z.1 (hamiltonianField z).1 ∧ TangentAt z.2 (hamiltonianField z).2 :=
  ⟨geodesicField_tangent hz.1 _, geodesicField_tangent hz.2.1 _⟩

/-- Hamilton's identity with the ambient canonical two-form restricted to
directions tangent to the product of sphere phases. -/
theorem hamiltonianField_contract {z : (E × E) × (F × F)} (hz : z ∈ nonzeroPhase E F)
    {w : (E × E) × (F × F)} (hw₁ : TangentAt z.1 w.1) (hw₂ : TangentAt z.2 w.2) :
    fderiv ℝ hamiltonian z w =
      ambientOmega (hamiltonianField z).1 w.1 + ambientOmega (hamiltonianField z).2 w.2 := by
  have hA := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).snd).norm_sq
  have hB := ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).snd).norm_sq
  have hden : ‖z.1.2‖ ^ 2 + ‖z.2.2‖ ^ 2 ≠ 0 := ne_of_gt hz.2.2
  have hInv := (hasFDerivAt_inv hden).comp z (hA.add hB)
  have hd := (hA.fun_mul hInv).fderiv
  simp only [Function.comp_apply, Pi.add_apply] at hd
  change fderiv ℝ (fun x : (E × E) × (F × F) =>
    ‖x.1.2‖ ^ 2 * (‖x.1.2‖ ^ 2 + ‖x.2.2‖ ^ 2)⁻¹) z w = _
  rw [hd]
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul,
    ambientOmega_apply, hamiltonianField, geodesicField, real_inner_smul_left, real_inner_smul_right,
    hw₁.1, hw₂.1, mul_zero, sub_zero, totalSpeed, squaredSpeed]
  rw [real_inner_comm z.1.2 w.1.2, real_inner_comm z.2.2 w.2.2]
  field_simp
  ring


private theorem ambientOmega_nondegenerate {z v : E × E} (hz : OnSphere z)
    (hv : TangentAt z v) (h : ∀ w, TangentAt z w → ambientOmega v w = 0) :
    v = 0 := by
  have hbase : v.1 = 0 := by
    have hw : TangentAt z (0, v.1) := by simp [TangentAt, hv.1]
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have eq := h (0, v.1) hw
    simpa only [ambientOmega_apply, inner_zero_right, sub_zero] using eq
  have hp : ⟪z.1, v.2⟫_ℝ = 0 := by
    simpa only [hbase, inner_zero_right, add_zero] using hv.2
  let w : E × E := (v.2, (-⟪z.2, v.2⟫_ℝ) • z.1)
  have hw : TangentAt z w := by
    constructor
    · exact hp
    · simp [w, real_inner_smul_right, hz.1]
  have hmomentum : v.2 = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simpa only [w, ambientOmega_apply, hbase, inner_zero_right, zero_sub, neg_eq_zero] using h w hw
  exact Prod.ext hbase hmomentum

private theorem tangentAt_sub {z a b : E × E} (ha : TangentAt z a) (hb : TangentAt z b) :
    TangentAt z (a - b) := by
  constructor
  · simp [inner_sub_right, ha.1, hb.1]
  · dsimp
    rw [inner_sub_right, inner_sub_right]
    linarith [ha.2, hb.2]

/-- The constrained two-form determines a unique Hamiltonian vector. -/
theorem hamiltonianField_unique {z v : (E × E) × (F × F)} (hz : z ∈ nonzeroPhase E F)
    (hv₁ : TangentAt z.1 v.1) (hv₂ : TangentAt z.2 v.2)
    (h : ∀ w, TangentAt z.1 w.1 → TangentAt z.2 w.2 →
      fderiv ℝ hamiltonian z w = ambientOmega v.1 w.1 + ambientOmega v.2 w.2) :
    v = hamiltonianField z := by
  obtain ⟨hy₁, hy₂⟩ := hamiltonianField_tangent hz
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply ambientOmega_nondegenerate hz.1 (tangentAt_sub hv₁ hy₁)
    intro w hw
    have hz₀ : TangentAt z.2 (0 : F × F) := by simp [TangentAt]
    have eq := (h (w, 0) hw hz₀).symm.trans
      (hamiltonianField_contract (w := (w, 0)) hz hw hz₀)
    simp only [ambientOmega_apply, Prod.fst_zero, Prod.snd_zero, inner_zero_left,
      inner_zero_right, sub_zero, add_zero] at eq
    simp only [ambientOmega_apply, Prod.fst_sub, Prod.snd_sub, inner_sub_right, inner_sub_left]
    linarith
  · apply sub_eq_zero.mp
    apply ambientOmega_nondegenerate hz.2.1 (tangentAt_sub hv₂ hy₂)
    intro w hw
    have hz₀ : TangentAt z.1 (0 : E × E) := by simp [TangentAt]
    have eq := (h (0, w) hz₀ hw).symm.trans
      (hamiltonianField_contract (w := (0, w)) hz hz₀ hw)
    simp only [ambientOmega_apply, Prod.fst_zero, Prod.snd_zero, inner_zero_left,
      inner_zero_right, sub_zero, zero_add] at eq
    simp only [ambientOmega_apply, Prod.fst_sub, Prod.snd_sub, inner_sub_right, inner_sub_left]
    linarith

/-- The round geodesic with its transported velocity, at the given time scale. -/
def geodesicAt (z : E × E) (rate t : ℝ) : E × E :=
  let r := ‖z.2‖
  let u := r⁻¹ • z.2
  let a := rate * r * t
  (Real.cos a • z.1 + Real.sin a • u,
   r • ((-Real.sin a) • z.1 + Real.cos a • u))

@[simp] theorem geodesicAt_zero (z : E × E) (rate : ℝ) : geodesicAt z rate 0 = z := by
  by_cases h : z.2 = 0
  · simpa [geodesicAt, h] using
      (show (z.1, (0 : E)) = z from Prod.ext rfl h.symm)
  · simp [geodesicAt, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h)]

private theorem rotation_inner {u v : E} (hu : ⟪u, u⟫_ℝ = 1)
    (hv : ⟪v, v⟫_ℝ = 1) (ho : ⟪u, v⟫_ℝ = 0) (a b c d : ℝ) :
    ⟪a • u + b • v, c • u + d • v⟫_ℝ = a * c + b * d := by
  have ho' := (real_inner_comm u v).trans ho
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hu, hv, ho, ho']
  ring

theorem geodesicAt_preserves {z : E × E} (hz : OnSphere z) (rate t : ℝ) :
    OnSphere (geodesicAt z rate t) ∧ squaredSpeed (geodesicAt z rate t) = squaredSpeed z := by
  by_cases h : z.2 = 0
  · simpa [geodesicAt, h, OnSphere, squaredSpeed] using hz.1
  let r := ‖z.2‖
  let u := r⁻¹ • z.2
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr h
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hr, r]
  have horth : ⟪z.1, u⟫_ℝ = 0 := by simp [u, real_inner_smul_right, hz.2]
  have hi (a b c d : ℝ) := rotation_inner
    (show ⟪z.1, z.1⟫_ℝ = 1 by rw [real_inner_self_eq_norm_sq, hz.1]; norm_num)
    (show ⟪u, u⟫_ℝ = 1 by rw [real_inner_self_eq_norm_sq, hu]; norm_num) horth a b c d
  let s := Real.sin (rate * r * t)
  let c := Real.cos (rate * r * t)
  have hs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  let q' := c • z.1 + s • u
  let e' := (-s) • z.1 + c • u
  have hq' : ⟪q', q'⟫_ℝ = 1 := by rw [show ⟪q', q'⟫_ℝ = _ from hi c s c s]; nlinarith
  have he' : ⟪e', e'⟫_ℝ = 1 := by rw [show ⟪e', e'⟫_ℝ = _ from hi (-s) c (-s) c]; nlinarith
  have ho' : ⟪q', e'⟫_ℝ = 0 := by rw [show ⟪q', e'⟫_ℝ = _ from hi c s (-s) c]; ring
  change (‖q'‖ = 1 ∧ ⟪q', r • e'⟫_ℝ = 0) ∧ ‖r • e'‖ ^ 2 = r ^ 2
  rw [real_inner_self_eq_norm_sq] at hq' he'
  refine ⟨⟨by nlinarith [norm_nonneg q'], by simp [real_inner_smul_right, ho']⟩, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z.2), mul_pow, he', mul_one]

theorem hasDerivAt_geodesicAt {z : E × E} (hz : OnSphere z) (rate t : ℝ) :
    HasDerivAt (geodesicAt z rate) (geodesicField (geodesicAt z rate t) rate) t := by
  by_cases h : z.2 = 0
  · change HasDerivAt (fun s => geodesicAt z rate s) (geodesicField (geodesicAt z rate t) rate) t
    have hzero : (0, 0) = (0 : E × E) := rfl
    simpa [geodesicAt, geodesicField, squaredSpeed, h, hzero] using
      (hasDerivAt_const t (z.1, (0 : E)))
  let r := ‖z.2‖
  let u := r⁻¹ • z.2
  let a (b : ℝ) := rate * r * b
  have ha : HasDerivAt a (rate * r) t := by
    simpa [a] using (hasDerivAt_id t).const_mul (rate * r)
  have hq := (ha.cos.smul_const z.1).add (ha.sin.smul_const u)
  have hp := ((ha.sin.neg.smul_const z.1).add (ha.cos.smul_const u)).const_smul r
  have hspeed := (geodesicAt_preserves hz rate t).2
  change HasDerivAt (geodesicAt z rate)
    (rate • (geodesicAt z rate t).2,
      -(rate * squaredSpeed (geodesicAt z rate t)) • (geodesicAt z rate t).1) t
  rw [hspeed]
  convert hq.prodMk hp using 1
  · rfl
  · apply Prod.ext <;>
      simp only [geodesicAt, smul_add, smul_smul, squaredSpeed, a, r, u] <;>
      congr 1 <;> congr 1 <;> ring

/-- A solution at every real time, including initial states where one factor has zero speed. -/
def trajectory (z : (E × E) × (F × F)) (t : ℝ) : (E × E) × (F × F) :=
  (geodesicAt z.1 (2 * squaredSpeed z.2 / totalSpeed z ^ 2) t,
   geodesicAt z.2 (-(2 * squaredSpeed z.1 / totalSpeed z ^ 2)) t)

@[simp] theorem trajectory_zero (z : (E × E) × (F × F)) : trajectory z 0 = z := by
  simp [trajectory]

theorem trajectory_properties {z : (E × E) × (F × F)} (hz : z ∈ nonzeroPhase E F) (t : ℝ) :
    trajectory z t ∈ speedLevel (totalSpeed z) ∧
    HasDerivAt (trajectory z) (hamiltonianField (trajectory z t)) t := by
  obtain ⟨h₁, hA⟩ := geodesicAt_preserves hz.1
    (2 * squaredSpeed z.2 / totalSpeed z ^ 2) t
  obtain ⟨h₂, hB⟩ := geodesicAt_preserves hz.2.1
    (-(2 * squaredSpeed z.1 / totalSpeed z ^ 2)) t
  change squaredSpeed (trajectory z t).1 = squaredSpeed z.1 at hA
  change squaredSpeed (trajectory z t).2 = squaredSpeed z.2 at hB
  have htotal : totalSpeed (trajectory z t) = totalSpeed z := by rw [totalSpeed, hA, hB]; rfl
  refine ⟨⟨⟨h₁, h₂⟩, htotal⟩, ?_⟩
  unfold hamiltonianField
  rw [hA, hB, htotal]
  exact (hasDerivAt_geodesicAt hz.1 _ _).prodMk (hasDerivAt_geodesicAt hz.2.1 _ _)

private theorem squaredSpeed_deriv_zero {curve : ℝ → E × E} {t rate : ℝ}
    (hz : OnSphere (curve t)) (h : HasDerivAt curve (geodesicField (curve t) rate) t) :
    HasDerivAt (fun s => squaredSpeed (curve s)) 0 t := by
  have hp : HasDerivAt (fun s => (curve s).2) (geodesicField (curve t) rate).2 t := by
    simpa [ContinuousLinearMap.comp_apply] using h.hasFDerivAt.snd.hasDerivAt
  have ho : ⟪(curve t).2, (curve t).1⟫_ℝ = 0 := (real_inner_comm _ _).trans hz.2
  simpa [squaredSpeed, geodesicField, real_inner_smul_right, ho] using hp.norm_sq

/-- Every solution on an open interval stays on the level of its initial speed. -/
theorem integralCurve_mem_speedLevel {curve : ℝ → (E × E) × (F × F)}
    {I : Set ℝ} (hI : IsOpen I) (hconn : IsPreconnected I)
    (hphase : ∀ t ∈ I, curve t ∈ nonzeroPhase E F)
    (hcurve : ∀ t ∈ I, HasDerivAt curve (hamiltonianField (curve t)) t)
    {t₀ : ℝ} (h₀ : t₀ ∈ I) {t : ℝ} (ht : t ∈ I) :
    curve t ∈ speedLevel (totalSpeed (curve t₀)) := by
  have htotal (s : ℝ) (hs : s ∈ I) : HasDerivAt (fun r => totalSpeed (curve r)) 0 s := by
    have h₁ : HasDerivAt (fun r => (curve r).1) (hamiltonianField (curve s)).1 s := by
      simpa [ContinuousLinearMap.comp_apply] using (hcurve s hs).hasFDerivAt.fst.hasDerivAt
    have h₂ : HasDerivAt (fun r => (curve r).2) (hamiltonianField (curve s)).2 s := by
      simpa [ContinuousLinearMap.comp_apply] using (hcurve s hs).hasFDerivAt.snd.hasDerivAt
    have h := (squaredSpeed_deriv_zero (hphase s hs).1 h₁).add
      (squaredSpeed_deriv_zero (hphase s hs).2.1 h₂)
    change HasDerivAt (fun r => totalSpeed (curve r)) (0 + 0) s at h
    simpa only [add_zero] using h
  exact ⟨⟨(hphase t ht).1, (hphase t ht).2.1⟩, hI.is_const_of_deriv_eq_zero hconn
    (fun s hs => (htotal s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (htotal s hs).deriv) ht h₀⟩

/-- The example for the unit round sphere and circle has compact confinement in
the punctured ambient model at every initial point. -/
theorem sphereCircle_compact_confinement
    (z : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ×
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (hz : z ∈ nonzeroPhase (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2))) :
    ∃ K, IsCompact K ∧
      K ⊆ nonzeroPhase (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ t, trajectory z t ∈ K ∧ HasDerivAt (trajectory z)
        (hamiltonianField (trajectory z t)) t) := by
  refine ⟨speedLevel (totalSpeed z), isCompact_speedLevel _, ?_, trajectory_properties hz⟩
  intro w hw
  exact ⟨hw.1.1, hw.1.2, hw.2.symm ▸ hz.2.2⟩

end Taghavi.CompactProduct
