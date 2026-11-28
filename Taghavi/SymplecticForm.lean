module

public import Taghavi.Cotangent
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The canonical cotangent form as an exterior derivative -/

@[expose] public section
noncomputable section
namespace Taghavi.Cotangent
open ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The tautological form in cotangent coordinates, in Mathlib's representation
of differential one-forms. Its dependence on the coordinate point is linear. -/
def thetaOneForm : Phase E →L[ℝ] (Phase E [⋀^Fin 1]→L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => ofSubsingleton ℝ (Phase E) ℝ (0 : Fin 1) (theta z)
      map_add' := fun a b => by ext u; rfl
      map_smul' := fun r a => by ext u; rfl }

/-- The bilinear form used in the Hamilton equations is minus Mathlib's exterior
derivative of the actual tautological one-form in cotangent coordinates. -/
theorem omega_eq_neg_extDeriv_theta (z : Phase E) (v : Fin 2 → Phase E) :
    omega (v 0) (v 1) = -extDeriv (thetaOneForm (E := E)) z v := by
  have eval (u : Fin 1 → Phase E) :
      fderiv ℝ (fun y : Phase E => thetaOneForm y u) z =
        (ContinuousLinearMap.apply ℝ ℝ (u 0).1).comp (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (u 0).1).comp (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ))).fderiv
  have dθ := ContinuousLinearMap.differentiableAt (𝕜 := ℝ) (E := Phase E)
    (F := Phase E [⋀^Fin 1]→L[ℝ] ℝ) (x := z) (thetaOneForm (E := E))
  have de := extDeriv_apply (n := 1) (ω := ⇑(thetaOneForm (E := E))) (x := z) dθ v
  rw [de, Fin.sum_univ_two, eval, eval]
  change (v 1).2 (v 0).1 - (v 0).2 (v 1).1 =
    -(((-1 : ℤ)^0) • (v 0).2 (v 1).1 + ((-1 : ℤ)^1) • (v 1).2 (v 0).1)
  simp
  abel

end Taghavi.Cotangent
