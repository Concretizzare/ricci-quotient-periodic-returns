module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! # The round metric in Mathlib's stereographic charts

Mathlib's chart of the unit sphere at `x` is the stereographic projection from `-x`,
with inverse `w ↦ (‖w‖² + 4)⁻¹ • (4 • w + (‖w‖² - 4) • v)` (`stereoInvFunAux`, `v = -x`).
We prove that this parametrization is conformal with factor `16 / (‖w‖² + 4)²`
(`inner_fderiv_stereoInvFunAux`) and compute the first two derivatives of the
conformal factor at the chart center (`hasFDerivAt_confFactor`, `hasFDerivAt_confDeriv_zero`).
-/

@[expose] public section
noncomputable section

namespace Taghavi.RoundChart
open Set Filter Metric
open scoped InnerProductSpace RealInnerProductSpace Topology

section Stereo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of the inverse stereographic map, applied to a vector. -/
theorem fderiv_stereoInvFunAux_apply (v w u : E) :
    fderiv ℝ (stereoInvFunAux v) w u =
      (-(2 * ⟪w, u⟫) / (‖w‖ ^ 2 + 4) ^ 2) • ((4 : ℝ) • w + (‖w‖ ^ 2 - 4) • v) +
        (‖w‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • u + (2 * ⟪w, u⟫) • v) := by
  have hs : (‖w‖ ^ 2 + 4) ≠ 0 := by positivity
  have h0 : HasFDerivAt (fun w : E => ‖w‖ ^ 2) (2 • (innerSL ℝ w).comp (ContinuousLinearMap.id ℝ E)) w :=
    (hasFDerivAt_id w).norm_sq
  have h1 : HasFDerivAt (fun w : E => (‖w‖ ^ 2 + 4)⁻¹)
      ((-((‖w‖ ^ 2 + 4) ^ 2)⁻¹) • (2 • (innerSL ℝ w).comp (ContinuousLinearMap.id ℝ E))) w :=
    (hasDerivAt_inv hs).comp_hasFDerivAt w (h0.add_const 4)
  have h2 : HasFDerivAt (fun w : E => (4 : ℝ) • w + (‖w‖ ^ 2 - 4) • v)
      ((4 : ℝ) • ContinuousLinearMap.id ℝ E +
        (2 • (innerSL ℝ w).comp (ContinuousLinearMap.id ℝ E)).smulRight v) w :=
    ((hasFDerivAt_id w).const_smul (4 : ℝ)).add ((h0.sub_const 4).smul_const v)
  have h : HasFDerivAt (fun w : E => (‖w‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • w + (‖w‖ ^ 2 - 4) • v)) _ w :=
    h1.smul h2
  have e : stereoInvFunAux v = fun w : E => (‖w‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • w + (‖w‖ ^ 2 - 4) • v) :=
    rfl
  rw [e, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, ContinuousLinearMap.coe_id', id,
    smul_eq_mul, nsmul_eq_mul]
  rw [div_eq_mul_inv, neg_mul, ← smul_smul]
  module

/-- **Conformality of the stereographic parametrization.** -/
theorem inner_fderiv_stereoInvFunAux {v w u u' : E} (hv : ‖v‖ = 1) (hw : ⟪w, v⟫ = 0)
    (hu : ⟪u, v⟫ = 0) (hu' : ⟪u', v⟫ = 0) :
    ⟪fderiv ℝ (stereoInvFunAux v) w u, fderiv ℝ (stereoInvFunAux v) w u'⟫ =
      16 / (‖w‖ ^ 2 + 4) ^ 2 * ⟪u, u'⟫ := by
  have hs : (‖w‖ ^ 2 + 4) ≠ 0 := by positivity
  have hvw : ⟪v, w⟫ = 0 := by rw [real_inner_comm]; exact hw
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact hu
  have hvu' : ⟪v, u'⟫ = 0 := by rw [real_inner_comm]; exact hu'
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hww : ⟪w, w⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  rw [fderiv_stereoInvFunAux_apply, fderiv_stereoInvFunAux_apply]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hw, hu, hu', hvw, hvu, hvu', hvv, hww, real_inner_comm u w, real_inner_comm u' w,
    real_inner_comm u' u]
  field_simp
  ring

end Stereo

section Factor

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The conformal factor `16 / (‖w‖² + 4)²`. -/
def confFactor (w : G) : ℝ := 16 / (‖w‖ ^ 2 + 4) ^ 2

/-- Its derivative, `-64 (‖w‖² + 4)⁻³ ⟪w, ·⟫`. -/
def confDeriv (w : G) : G →L[ℝ] ℝ := (-64 / (‖w‖ ^ 2 + 4) ^ 3) • innerSL ℝ w

@[simp] theorem confFactor_zero : confFactor (0 : G) = 1 := by norm_num [confFactor]

theorem hasFDerivAt_confFactor (w : G) : HasFDerivAt confFactor (confDeriv w) w := by
  have hs : (‖w‖ ^ 2 + 4) ≠ 0 := by positivity
  have h0 : HasFDerivAt (fun w : G => ‖w‖ ^ 2 + 4)
      (2 • (innerSL ℝ w).comp (ContinuousLinearMap.id ℝ G)) w :=
    ((hasFDerivAt_id w).norm_sq).add_const 4
  have h1 := (hasDerivAt_inv (pow_ne_zero 2 hs)).comp_hasFDerivAt w (h0.pow 2)
  have h2 := h1.const_mul 16
  have e : (fun w : G => 16 * (((fun y : ℝ => y⁻¹) ∘ fun w : G => (‖w‖ ^ 2 + 4) ^ 2) w)) =
      confFactor := by
    funext w; simp [confFactor, div_eq_mul_inv]
  rw [e] at h2
  convert h2 using 1
  ext u
  simp only [confDeriv, smul_apply, innerSL_apply_apply, smul_eq_mul,
    ContinuousLinearMap.coe_comp, Function.comp_apply,
    nsmul_eq_mul, ContinuousLinearMap.coe_id', id, pow_one]
  field_simp
  ring

@[simp] theorem confDeriv_zero : confDeriv (0 : G) = 0 := by simp [confDeriv]

theorem hasFDerivAt_confDeriv_zero :
    HasFDerivAt (confDeriv (G := G)) (-(innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ)) 0 := by
  have hc : HasFDerivAt (fun w : G => -64 / (‖w‖ ^ 2 + 4) ^ 3)
      (fderiv ℝ (fun w : G => -64 / (‖w‖ ^ 2 + 4) ^ 3) 0) 0 := by
    apply DifferentiableAt.hasFDerivAt
    simp_rw [div_eq_mul_inv]
    exact ((((hasFDerivAt_id (0 : G)).norm_sq).add_const 4).differentiableAt.pow 3).inv
      (by norm_num) |>.const_mul _
  have h : HasFDerivAt (fun w : G => (-64 / (‖w‖ ^ 2 + 4) ^ 3) • innerSL ℝ w) _ 0 :=
    hc.smul (innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).hasFDerivAt
  have e : (confDeriv : G → G →L[ℝ] ℝ) = fun w : G => (-64 / (‖w‖ ^ 2 + 4) ^ 3) • innerSL ℝ w :=
    rfl
  rw [e]
  convert h using 1
  ext u y
  simp only [neg_apply, innerSL_apply_apply, norm_zero, map_zero,
    ContinuousLinearMap.smulRight_zero, add_zero, smul_apply]
  norm_num

end Factor

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (Module.finrank ℝ E = n + 1)]

/-- The linear isometry used by Mathlib inside `stereographic'`. -/
abbrev frame (v : sphere (0 : E) 1) : (ℝ ∙ (v : E))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere v)).repr

/-- The inverse stereographic chart `stereographic' n v`, with values in the ambient space. -/
def param (v : sphere (0 : E) 1) (p : EuclideanSpace ℝ (Fin n)) : E :=
  ((stereographic' n v).symm p : E)

theorem param_eq (v : sphere (0 : E) 1) :
    param (n := n) v = fun p => stereoInvFunAux (v : E) ((frame v).symm p : E) := by
  funext p
  rw [param, stereographic'_symm_apply]
  simp only [stereoInvFunAux_apply, smul_add]

/-- The linear part `p ↦ (frame v).symm p` with values in `E`. -/
def frameL (v : sphere (0 : E) 1) : EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
  (ℝ ∙ (v : E))ᗮ.subtypeL.comp (frame v).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem frameL_apply (v : sphere (0 : E) 1) (p : EuclideanSpace ℝ (Fin n)) :
    frameL v p = ((frame v).symm p : E) := rfl

theorem hasFDerivAt_param (v : sphere (0 : E) 1) (p : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (param v) ((fderiv ℝ (stereoInvFunAux (v : E)) (frameL v p)).comp (frameL v)) p := by
  rw [param_eq]
  have hS : HasFDerivAt (stereoInvFunAux (v : E)) (fderiv ℝ (stereoInvFunAux (v : E)) (frameL v p))
      (frameL v p) :=
    ((contDiff_stereoInvFunAux (v := (v : E)) (m := 1)).differentiable one_ne_zero _).hasFDerivAt
  exact hS.comp p (frameL v).hasFDerivAt

/-- **Mathlib's sphere charts are conformal**, with factor `16 / (‖p‖² + 4)²`. -/
theorem inner_fderiv_param (v : sphere (0 : E) 1) (p a b : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (param v) p a, fderiv ℝ (param v) p b⟫ = confFactor p * ⟪a, b⟫ := by
  rw [(hasFDerivAt_param v p).fderiv]
  have orth (q : EuclideanSpace ℝ (Fin n)) : ⟪frameL v q, (v : E)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp ((frame v).symm q).2
  have hn : ‖frameL v p‖ = ‖p‖ := by
    simp only [frameL, ContinuousLinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, ContinuousLinearEquiv.coe_coe]
    exact (Submodule.norm_coe _).trans ((frame v).symm.norm_map p)
  have hi : ⟪frameL v a, frameL v b⟫ = ⟪a, b⟫ := by
    simp only [frameL, ContinuousLinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, ContinuousLinearEquiv.coe_coe]
    rw [← Submodule.coe_inner]
    exact (frame v).symm.inner_map_map a b
  simp only [ContinuousLinearMap.comp_apply]
  rw [inner_fderiv_stereoInvFunAux (norm_eq_of_mem_sphere v) (orth p) (orth a) (orth b), hn, hi,
    confFactor]

end Sphere

end Taghavi.RoundChart
