module

public import Taghavi.RoundRicci
public import Taghavi.ProductTransfer

/-! # The comparison `hH`: Ricci quotient of the round metric along `productLift`

For the round product metric on `Sⁿ × Sᵐ` (instance `RoundMetric.roundBundle`) and Mathlib's
Levi-Civita connection, the Rayleigh quotient of the Ricci tensor on the metric dual of a
nonzero covector `z` is, with `productLift z = ((q₁, p₁), (q₂, p₂))`,

  `((n - 1) ‖p₁‖² + (m - 1) ‖p₂‖²) / (‖p₁‖² + ‖p₂‖²)` (`hamiltonian_eq`).

For `S² × S¹` this is `CompactProduct.hamiltonian ∘ productLift` (`hH_sphereCircle`), so the
comparison hypothesis of `ProductTransfer.sphereCircle_confinement_of_comparison` holds and the
confinement statement becomes unconditional (`sphereCircle_confinement`).
-/

@[expose] public section
noncomputable section

namespace Taghavi.RoundMetric
open Bundle Set Filter Function Metric ProductLift RoundChart
open scoped Manifold Bundle Topology ContDiff InnerProductSpace RealInnerProductSpace

set_option backward.isDefEq.respectTransparency false

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {n m : ℕ} [Fact (Module.finrank ℝ E = n + 1)] [Fact (Module.finrank ℝ F = m + 1)]

local notation "I" => ProdModel n m

/-- At the chart center, the model pairings are the ambient squared norms of the two
components of `Dι`. -/
theorem Q_eq_norm_dIncl (y : SphereProduct E F) (a : TangentSpace I y) :
    Q₁ a a = ‖(dIncl y a).1‖ ^ 2 ∧ Q₂ a a = ‖(dIncl y a).2‖ ^ 2 := by
  have h1 := RicciCoordinates.extend_in_chart I y y (mem_chart_source _ y) a
  rw [FiberBundle.extend_apply_self, coord_apply, extChartAt_self] at h1
  have h2 := dIncl_mfderivWithin_symm y 0 a (extChartAt_symm_zero y)
  rw [← h1] at h2
  rw [h2, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_fderiv_param,
    inner_fderiv_param]
  simp [Q₁, Q₂]

/-- The metric dual of a covector is sent by `Dι` to the two momenta of `productLift`. -/
theorem dIncl_sharp (o₁ : sphere (0 : E) 1) (o₂ : sphere (0 : F) 1)
    (z : ProductCotangent E F n m) :
    dIncl z.1 (Musical.sharp I z).2 =
      ((productLift o₁ o₂ z).1.2, (productLift o₁ o₂ z).2.2) := by
  set y := z.1
  set v : TangentSpace I y := (Musical.sharp I z).2
  set D := dIncl y v
  set p₁ := (productLift o₁ o₂ z).1.2
  set p₂ := (productLift o₁ o₂ z).2.2
  have hv (u : TangentSpace I y) : ⟪D.1, (dIncl y u).1⟫ + ⟪D.2, (dIncl y u).2⟫ = z.2 u := by
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := TangentSpace I y) (x := u) (y := z.2)
    rw [inner_eq] at this
    exact this
  have hpair (u : TangentSpace I y) : ⟪p₁, (dIncl y u).1⟫ + ⟪p₂, (dIncl y u).2⟫ = z.2 u := by
    have := congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L u) (pairing_productLift_comp o₁ o₂ z)
    simpa only [ContinuousLinearMap.comp_apply, pairing_apply] using this
  obtain ⟨hD₁, hD₂⟩ := inner_mfderiv_incl y v
  have hp₁ : ⟪(y.1 : E), p₁⟫ = 0 := (productLift_mem o₁ o₂ z).1.2
  have hp₂ : ⟪(y.2 : F), p₂⟫ = 0 := (productLift_mem o₁ o₂ z).2.2
  obtain ⟨c₁, c₂, hc⟩ := dIncl_mfderiv_retr (n := n) (m := m) o₁ o₂ y (D.1 - p₁) (D.2 - p₂)
  have key := (hv (mfderiv 𝓘(ℝ, E × F) (ProdModel n m) (retr o₁ o₂) (incl y)
    (D.1 - p₁, D.2 - p₂))).trans (hpair _).symm
  rw [hc] at key
  have hb : ⟪D.1 - p₁, (y.1 : E)⟫ = 0 := by
    rw [inner_sub_left, real_inner_comm, hD₁, real_inner_comm, hp₁, sub_zero]
  have hd : ⟪D.2 - p₂, (y.2 : F)⟫ = 0 := by
    rw [inner_sub_left, real_inner_comm, hD₂, real_inner_comm, hp₂, sub_zero]
  have hsum : ‖D.1 - p₁‖ ^ 2 + ‖D.2 - p₂‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have e1 : ⟪D.1, D.1 - p₁ + c₁ • (y.1 : E)⟫ - ⟪p₁, D.1 - p₁ + c₁ • (y.1 : E)⟫ =
        ⟪D.1 - p₁, D.1 - p₁⟫ := by
      rw [← inner_sub_left, inner_add_right, real_inner_smul_right, hb, mul_zero, add_zero]
    have e2 : ⟪D.2, D.2 - p₂ + c₂ • (y.2 : F)⟫ - ⟪p₂, D.2 - p₂ + c₂ • (y.2 : F)⟫ =
        ⟪D.2 - p₂, D.2 - p₂⟫ := by
      rw [← inner_sub_left, inner_add_right, real_inner_smul_right, hd, mul_zero, add_zero]
    simp only at key
    linarith
  have h1 : D.1 - p₁ = 0 := by
    have : ‖D.1 - p₁‖ ^ 2 = 0 := by linarith [sq_nonneg ‖D.1 - p₁‖, sq_nonneg ‖D.2 - p₂‖]
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp this)
  have h2 : D.2 - p₂ = 0 := by
    have : ‖D.2 - p₂‖ ^ 2 = 0 := by linarith [sq_nonneg ‖D.1 - p₁‖, sq_nonneg ‖D.2 - p₂‖]
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp this)
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

/-- **The Ricci quotient of the round product metric along `productLift`.** -/
theorem hamiltonian_eq (o₁ : sphere (0 : E) 1) (o₂ : sphere (0 : F) 1)
    (z : ProductCotangent E F n m) :
    Musical.hamiltonian I (RicciTensor.metricRicci I) z =
      (((n : ℝ) - 1) * ‖(productLift o₁ o₂ z).1.2‖ ^ 2 +
          ((m : ℝ) - 1) * ‖(productLift o₁ o₂ z).2.2‖ ^ 2) /
        (‖(productLift o₁ o₂ z).1.2‖ ^ 2 + ‖(productLift o₁ o₂ z).2.2‖ ^ 2) := by
  set v : TangentSpace I z.1 := (Musical.sharp I z).2
  change RicciTensor.metricRicci I z.1 v v / ‖v‖ ^ 2 = _
  obtain ⟨h₁, h₂⟩ := Q_eq_norm_dIncl z.1 v
  have hD := dIncl_sharp o₁ o₂ z
  rw [metricRicci_eq, ← real_inner_self_eq_norm_sq, inner_center, h₁, h₂]
  change (((n : ℝ) - 1) * ‖(dIncl z.1 v).1‖ ^ 2 + ((m : ℝ) - 1) * ‖(dIncl z.1 v).2‖ ^ 2) /
      (‖(dIncl z.1 v).1‖ ^ 2 + ‖(dIncl z.1 v).2‖ ^ 2) = _
  rw [hD]

section SphereCircle

local instance factThree : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩
local instance factTwo : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨by simp⟩

/-- **The comparison `hH` for `S² × S¹`**: on the nonzero cotangent vectors, the Ricci quotient
of the round product metric (Mathlib's Levi-Civita connection) is `A / (A + B) ∘ productLift`. -/
theorem hH_sphereCircle
    (o₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (o₂ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (z : ProductCotangent (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1) (_ : z.2 ≠ 0) :
    Musical.hamiltonian (ProdModel 2 1) (RicciTensor.metricRicci (ProdModel 2 1)) z =
      CompactProduct.hamiltonian (productLift o₁ o₂ z) := by
  rw [hamiltonian_eq o₁ o₂ z]
  simp only [CompactProduct.hamiltonian, CompactProduct.squaredSpeed, CompactProduct.totalSpeed]
  norm_num

/-- **Compact confinement on `S² × S¹` for the Ricci quotient of the round metric**, now without
the comparison hypothesis: for every initial point `y` of the punctured cotangent bundle there
is a compact `K` in the punctured bundle containing every integral curve through `y` of the
canonical Hamiltonian field of `H = Ric(ξ♯, ξ♯) / |ξ♯|²`, on every open time interval. -/
theorem sphereCircle_confinement
    (o₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (o₂ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (y : ProductTransfer.Punctured (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1) :
    ∃ K : Set (ProductCotangent (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1),
      IsCompact K ∧
      K ⊆ (ProductTransfer.Punctured (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1 :
        Set (ProductCotangent (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1)) ∧
      (y : ProductCotangent (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1) ∈ K ∧
      ∀ (γ : ℝ → ProductTransfer.Punctured (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1)
        (J : Set ℝ), IsOpen J → IsPreconnected J → (0 : ℝ) ∈ J → γ 0 = y →
        (∀ t ∈ J, IsMIntegralCurveAt γ (ProductTransfer.canonicalField
          (Musical.hamiltonian (ProdModel 2 1) (RicciTensor.metricRicci (ProdModel 2 1)))) t) →
        ∀ t ∈ J, (γ t : ProductCotangent (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 2)) 2 1) ∈ K :=
  ProductTransfer.sphereCircle_confinement_of_comparison o₁ o₂ (hH_sphereCircle o₁ o₂) y

end SphereCircle

end Taghavi.RoundMetric
