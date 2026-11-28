module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Algebraic lemma: in dimension 3 the Ricci contraction determines the curvature

Let `T a b k l` be the components, in an orthonormal frame of a 3-dimensional space, of a
tensor with the symmetries of a lowered curvature tensor (convention `T a b k l = ⟪e_l, R(e_a,e_b)e_k⟫`):
antisymmetry in `a, b`, antisymmetry in `k, l` and pair symmetry. No Bianchi identity is needed:
in dimension 3 it is automatic (`Λ⁴ = 0`).

If the Ricci contraction `Ric_{jk} = ∑ᵢ T i j k i` equals `c δ_{jk}`, then
`T a b k l = (c/2)(δ_{al} δ_{bk} - δ_{ak} δ_{bl})`: constant sectional curvature `c/2`
(`components_of_einstein`, and `components_of_einstein'` for any index type of cardinality 3).
-/

@[expose] public section

namespace Taghavi.EinsteinAlgebra

/-- **Algebraic lemma in dimension 3**, on `Fin 3`. -/
theorem components_of_einstein (T : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (c : ℝ)
    (h₁ : ∀ a b k l, T a b k l = -T b a k l)
    (h₂ : ∀ a b k l, T a b k l = -T a b l k)
    (h₃ : ∀ a b k l, T a b k l = T k l a b)
    (hric : ∀ j k, ∑ i, T i j k i = c * if j = k then 1 else 0) (a b k l : Fin 3) :
    T a b k l = c / 2 * ((if a = l then 1 else 0) * (if b = k then 1 else 0) -
      (if a = k then 1 else 0) * (if b = l then 1 else 0)) := by
  have r00 := hric 0 0
  have r11 := hric 1 1
  have r22 := hric 2 2
  have r01 := hric 0 1
  have r02 := hric 0 2
  have r12 := hric 1 2
  simp only [Fin.sum_univ_three] at r00 r11 r22 r01 r02 r12
  norm_num at r00 r11 r22 r01 r02 r12
  have hx : T 0 1 0 1 = -(c / 2) := by
    linarith [h₁ 0 0 0 0, h₁ 1 0 0 1, h₁ 2 0 0 2, h₂ 0 1 1 0, h₁ 1 1 1 1, h₁ 2 1 1 2,
      h₂ 0 2 2 0, h₂ 1 2 2 1, h₁ 2 2 2 2]
  have hy : T 0 2 0 2 = -(c / 2) := by
    linarith [h₁ 0 0 0 0, h₁ 1 0 0 1, h₁ 2 0 0 2, h₂ 0 1 1 0, h₁ 1 1 1 1, h₁ 2 1 1 2,
      h₂ 0 2 2 0, h₂ 1 2 2 1, h₁ 2 2 2 2]
  have hz : T 1 2 1 2 = -(c / 2) := by
    linarith [h₁ 0 0 0 0, h₁ 1 0 0 1, h₁ 2 0 0 2, h₂ 0 1 1 0, h₁ 1 1 1 1, h₁ 2 1 1 2,
      h₂ 0 2 2 0, h₂ 1 2 2 1, h₁ 2 2 2 2]
  have o₁ : T 0 2 1 2 = 0 := by linarith [h₁ 0 0 1 0, h₂ 1 0 1 1, h₁ 2 0 1 2]
  have o₂ : T 0 1 1 2 = 0 := by linarith [h₁ 0 0 2 0, h₂ 2 0 2 2, h₁ 1 0 2 1, h₂ 0 1 2 1]
  have o₃ : T 0 1 0 2 = 0 := by linarith [h₂ 0 1 2 0, h₁ 1 1 2 1, h₂ 2 1 2 2]
  have e1 := h₁ a b k l
  have e2 := h₂ a b k l
  have e3 := h₂ b a k l
  have e4 := h₃ a b k l
  have e5 := h₃ b a k l
  have e6 := h₃ a b l k
  have e7 := h₃ b a l k
  clear h₁ h₂ h₃ hric r00 r11 r22 r01 r02 r12
  fin_cases a <;> fin_cases b <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.isValue, Fin.reduceEq, if_true, if_false, Fin.mk_zero, Fin.zero_eta,
      Fin.mk_one] at e1 e2 e3 e4 e5 e6 e7 ⊢ <;>
    norm_num at e1 e2 e3 e4 e5 e6 e7 ⊢ <;>
    linarith

/-- **Algebraic lemma in dimension 3**, for any index type in bijection with `Fin 3`. -/
theorem components_of_einstein' {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Fin 3 ≃ ι)
    (T : ι → ι → ι → ι → ℝ) (c : ℝ)
    (h₁ : ∀ a b k l, T a b k l = -T b a k l)
    (h₂ : ∀ a b k l, T a b k l = -T a b l k)
    (h₃ : ∀ a b k l, T a b k l = T k l a b)
    (hric : ∀ j k, ∑ i, T i j k i = c * if j = k then 1 else 0) (a b k l : ι) :
    T a b k l = c / 2 * ((if a = l then 1 else 0) * (if b = k then 1 else 0) -
      (if a = k then 1 else 0) * (if b = l then 1 else 0)) := by
  have h := components_of_einstein (fun a b k l => T (σ a) (σ b) (σ k) (σ l)) c
    (fun _ _ _ _ => h₁ _ _ _ _) (fun _ _ _ _ => h₂ _ _ _ _) (fun _ _ _ _ => h₃ _ _ _ _)
    (fun j k => by
      have hs := σ.sum_comp (fun i => T i (σ j) (σ k) i)
      rw [hs, hric]
      simp only [σ.apply_eq_iff_eq]) (σ.symm a) (σ.symm b) (σ.symm k) (σ.symm l)
  simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_eq, Equiv.apply_symm_apply,
    σ.symm.injective.eq_iff] using h

end Taghavi.EinsteinAlgebra
