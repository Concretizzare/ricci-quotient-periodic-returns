module

public import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! # Injectivity of a return derivative

A continuous linear map `L : ℝ × ℝ → V` is injective as soon as some functional `θ`
detects the first column `L (1, 0)` and kills the second column `L (0, 1)`, provided
that the second column is nonzero. This is the rank-two condition needed by the
countability argument in `Taghavi.lean`; it is not the full return theorem.
-/

@[expose] public section

namespace Taghavi

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A linear map on `ℝ × ℝ` is determined by its two columns. -/
theorem apply_pair_eq (L : (ℝ × ℝ) →L[ℝ] V) (a b : ℝ) :
    L (a, b) = a • L (1, 0) + b • L (0, 1) := by
  rw [← L.map_smul, ← L.map_smul, ← L.map_add]
  simp

/-- If `θ` sees the first column, kills the second, and the second column is nonzero,
then `L` is injective. -/
theorem returnDerivative_injective (L : (ℝ × ℝ) →L[ℝ] V) (θ : V →L[ℝ] ℝ)
    (hd : θ (L (1, 0)) ≠ 0) (hθX : θ (L (0, 1)) = 0) (hX : L (0, 1) ≠ 0) :
    Function.Injective L := by
  refine (injective_iff_map_eq_zero L).mpr ?_
  rintro ⟨a, b⟩ h
  rw [apply_pair_eq] at h
  -- Applying `θ` leaves `a * θ (L (1, 0)) = 0`, hence `a = 0`.
  have ha : a = 0 := by simpa [hθX, hd] using congrArg θ h
  subst ha
  -- What remains is `b • L (0, 1) = 0`, hence `b = 0`.
  have hb : b = 0 := by simpa [hX] using h
  simp [hb]

/-- Derivative-style form: if `L (u, v) = u • d + v • X` with `θ d = -t`, `t ≠ 0`,
`θ X = 0` and `X ≠ 0`, then `L` is injective. -/
theorem returnDerivative_injective_of_split (L : (ℝ × ℝ) →L[ℝ] V) (θ : V →L[ℝ] ℝ)
    {d X : V} {t : ℝ} (hL : ∀ u v : ℝ, L (u, v) = u • d + v • X)
    (hθd : θ d = -t) (ht : t ≠ 0) (hθX : θ X = 0) (hX : X ≠ 0) :
    Function.Injective L := by
  have h₁ : L (1, 0) = d := by simpa using hL 1 0
  have h₂ : L (0, 1) = X := by simpa using hL 0 1
  apply returnDerivative_injective L θ
  · simpa [h₁, hθd] using ht
  · rw [h₂, hθX]
  · rwa [h₂]

end Taghavi
