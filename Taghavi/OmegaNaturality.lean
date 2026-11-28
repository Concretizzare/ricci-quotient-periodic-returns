module

public import Taghavi.SymplecticForm
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Naturality and nondegeneracy of the canonical form in cotangent coordinates

1. `omega_preserved_of_theta_pullback`: a C² map that pulls the Liouville form back to
   itself preserves `ω = -dθ`. This is Mathlib's `extDeriv_pullback` (naturality of the
   exterior derivative under C² maps) applied to `thetaOneForm`, combined with
   `omega_eq_neg_extDeriv_theta`.
2. `omegaEquiv`: in finite dimension `ω` is a linear isomorphism onto the dual.
-/

@[expose] public section
noncomputable section
namespace Taghavi.Cotangent
open Filter ContinuousAlternatingMap
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Naturality of ω.** If a C² map `τ` pulls the Liouville form back to itself near
`x`, then its differential at `x` preserves `ω`. The proof differentiates the identity
`τ*θ = θ` with Mathlib's `extDeriv_pullback` and uses `ω = -dθ`. -/
theorem omega_preserved_of_theta_pullback {τ : Phase E → Phase F} {x : Phase E}
    (hτ : ContDiffAt ℝ 2 τ x)
    (hθ : ∀ᶠ y in 𝓝 x, (theta (τ y)).comp (fderiv ℝ τ y) = theta y) (u w : Phase E) :
    omega (fderiv ℝ τ x u) (fderiv ℝ τ x w) = omega u w := by
  have pull : (fun y => (thetaOneForm (E := F) (τ y)).compContinuousLinearMap (fderiv ℝ τ y))
      =ᶠ[𝓝 x] ⇑(thetaOneForm (E := E)) := by
    filter_upwards [hθ] with y hy
    ext v
    change theta (τ y) (fderiv ℝ τ y (v 0)) = theta y (v 0)
    rw [← hy]
    rfl
  have nat := extDeriv_pullback (thetaOneForm (E := F)).differentiableAt hτ (by simp)
  rw [pull.extDeriv_eq] at nat
  have h1 := omega_eq_neg_extDeriv_theta (τ x) ![fderiv ℝ τ x u, fderiv ℝ τ x w]
  have h2 := omega_eq_neg_extDeriv_theta x ![u, w]
  have h3 := congrArg (fun A => A ![u, w]) nat
  simp only [compContinuousLinearMap_apply] at h3
  have hv : (fderiv ℝ τ x ∘ ![u, w]) = ![fderiv ℝ τ x u, fderiv ℝ τ x w] := by
    funext i; fin_cases i <;> rfl
  rw [hv] at h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  rw [h1, h2, h3]

omit [FiniteDimensional ℝ E] in
/-- Nondegeneracy (same argument as `omega_injective` in `CanonicalFlow`). -/
theorem omega_injective' : Function.Injective (omega (E := E)) := by
  intro v w he
  apply Prod.ext
  · apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
    intro p
    simpa using congrArg (fun (L : Phase E →L[ℝ] ℝ) => L (0, p)) he
  · ext u
    simpa using congrArg (fun (L : Phase E →L[ℝ] ℝ) => L (u, 0)) he

omit [FiniteDimensional ℝ E] in
variable (E) in
/-- `ω` as a linear map into the dual. -/
def omegaₗ : Phase E →ₗ[ℝ] (Phase E →L[ℝ] ℝ) :=
    { toFun := omega
      map_add' := fun a b => by
        apply ContinuousLinearMap.ext; intro u
        change u.2 (a.1 + b.1) - (a.2 + b.2) u.1 = (u.2 a.1 - a.2 u.1) + (u.2 b.1 - b.2 u.1)
        rw [map_add, _root_.add_apply]; ring
      map_smul' := fun r a => by
        apply ContinuousLinearMap.ext; intro u
        change u.2 (r • a.1) - (r • a.2) u.1 = r • (u.2 a.1 - a.2 u.1)
        rw [map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring }

omit [FiniteDimensional ℝ E] in
theorem omegaₗ_apply (v : Phase E) : omegaₗ E v = omega v := rfl

theorem finrank_dual_phase :
    Module.finrank ℝ (Phase E →L[ℝ] ℝ) = Module.finrank ℝ (Phase E) := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Phase E) (F' := ℝ)).finrank_eq]
  exact Subspace.dual_finrank_eq

variable (E) in
set_option backward.isDefEq.respectTransparency false in
/-- `ω` as a linear isomorphism onto the dual. -/
def omegaLinearEquiv : Phase E ≃ₗ[ℝ] (Phase E →L[ℝ] ℝ) :=
  LinearEquiv.ofBijective (omegaₗ E)
    ⟨omega_injective', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := ℝ) (V := Phase E) (V₂ := Phase E →L[ℝ] ℝ) finrank_dual_phase.symm).mp omega_injective'⟩

variable (E) in
set_option backward.isDefEq.respectTransparency false in
/-- In finite dimension the canonical form identifies vectors and covectors. -/
def omegaEquiv : Phase E ≃L[ℝ] (Phase E →L[ℝ] ℝ) :=
  LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := Phase E) (F := Phase E →L[ℝ] ℝ)
    (omegaLinearEquiv E)

theorem omegaEquiv_apply (v : Phase E) : omegaEquiv E v = omega v := rfl

theorem omega_omegaEquiv_symm (α : Phase E →L[ℝ] ℝ) :
    omega ((omegaEquiv E).symm α) = α :=
  (omegaEquiv E).apply_symm_apply α

end Taghavi.Cotangent
