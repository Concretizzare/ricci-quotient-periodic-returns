module

public import Taghavi.RicciChartConnection
public import Taghavi.EinsteinAlgebra

/-! # In dimension 3 an Einstein metric has constant sectional curvature (pointwise)

For **any** smooth Riemannian metric on a manifold modelled on a 3-dimensional space, if the
Ricci tensor of Mathlib's Levi-Civita connection satisfies `Ric_x = c g_x` at a point `x`, then in
the standard orthonormal frame `e` of `T_x M` the fully lowered Levi-Civita curvature commutator is

  `⟪e l, R(e i, e j) e k⟫ = (c/2) (δ_il δ_jk - δ_ik δ_jl)`  (`commutator_of_einstein_dim3`).

The proof uses the metric two-jet formula `RicciCoordinates.lowerCurvature` and the existing
bridges `coordinateRicci_eq_leviCivitaRicci`, `lowerCurvature_eq_commutator`, then the algebraic
lemma `EinsteinAlgebra.components_of_einstein'`.
-/

@[expose] public section
noncomputable section

namespace Taghavi.EinsteinDim3
open Bundle FiberBundle Set RicciCoordinates
open scoped Manifold ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ## Symmetries of the lowered curvature, from the two-jet formula -/

theorem lowerCurvature_antisymm_left (x : M) (a b c d : TangentSpace I x) :
    lowerCurvature I x a b c d = -lowerCurvature I x b a c d := by
  simp only [lowerCurvature, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem lowerCurvature_antisymm_right (x : M) (a b c d : TangentSpace I x) :
    lowerCurvature I x a b c d = -lowerCurvature I x a b d c := by
  simp only [lowerCurvature, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem lowerCurvature_pair (x : M) (a b c d : TangentSpace I x) :
    lowerCurvature I x a b c d = lowerCurvature I x c d a b := by
  simp only [lowerCurvature]
  congr 1
  · have h1 : second I x c a d b = second I x a c b d := by
      rw [second_swap_directions I x c a, second_swap_components I x a c d b]
    have h2 : second I x d b c a = second I x b d a c := by
      rw [second_swap_directions I x d b, second_swap_components I x b d c a]
    have h3 : second I x c b d a = second I x b c a d := by
      rw [second_swap_directions I x c b, second_swap_components I x b c d a]
    have h4 : second I x d a c b = second I x a d b c := by
      rw [second_swap_directions I x d a, second_swap_components I x a d c b]
    rw [h1, h2, h3, h4]
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [christoffel_swap I x c a, christoffel_swap I x d b, christoffel_swap I x c b,
      christoffel_swap I x d a]
    ring

/-! ## The Einstein condition in dimension 3 -/

/-- **Einstein ⇒ constant curvature `c/2` at the point, in dimension 3**, for the two-jet
components in the standard orthonormal frame. -/
theorem lowerCurvature_of_einstein_dim3 (hdim : Module.finrank ℝ E = 3) (x : M) (c : ℝ)
    (hE : RicciTensor.metricRicci I x = c • innerₗ (TangentSpace I x))
    (i j k l : Fin (Module.finrank ℝ (TangentSpace I x))) :
    let e := stdOrthonormalBasis ℝ (TangentSpace I x)
    lowerCurvature I x (e i) (e j) (e k) (e l) =
      c / 2 * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if i = k then 1 else 0) * (if j = l then 1 else 0)) := by
  intro e
  have hfin : Module.finrank ℝ (TangentSpace I x) = 3 := hdim
  refine EinsteinAlgebra.components_of_einstein' (finCongr hfin.symm)
    (fun a b k l => lowerCurvature I x (e a) (e b) (e k) (e l)) c
    (fun _ _ _ _ => lowerCurvature_antisymm_left I x _ _ _ _)
    (fun _ _ _ _ => lowerCurvature_antisymm_right I x _ _ _ _)
    (fun _ _ _ _ => lowerCurvature_pair I x _ _ _ _) ?_ i j k l
  intro j k
  have h2 := congrArg (fun B : LinearMap.BilinForm ℝ (TangentSpace I x) =>
    B (e.toBasis j) (e.toBasis k)) (coordinateRicci_eq_leviCivitaRicci I x)
  simp only [hE, LinearMap.smul_apply, innerₗ_apply_apply, OrthonormalBasis.coe_toBasis,
    orthonormal_iff_ite.mp e.orthonormal j k, smul_eq_mul] at h2
  have h3 : coordinateRicci I x (e.toBasis j) (e.toBasis k) =
      ∑ i, lowerCurvature I x (e i) (e j) (e k) (e i) := by
    dsimp only [e]
    simp only [coordinateRicci, Module.Basis.constr_basis]
  simp only [OrthonormalBasis.coe_toBasis] at h3
  rw [← h3, h2]

/-- **Einstein ⇒ constant curvature `c/2` at the point, in dimension 3**, for the fully lowered
curvature commutator of Mathlib's Levi-Civita connection in the standard orthonormal frame. -/
theorem commutator_of_einstein_dim3 (hdim : Module.finrank ℝ E = 3) (x : M) (c : ℝ)
    (hE : RicciTensor.metricRicci I x = c • innerₗ (TangentSpace I x))
    (i j k l : Fin (Module.finrank ℝ (TangentSpace I x))) :
    let e := stdOrthonormalBasis ℝ (TangentSpace I x)
    ⟪e l, RicciTensor.commutator I (extend E (e i)) (extend E (e j)) (extend E (e k)) x⟫ =
      c / 2 * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if i = k then 1 else 0) * (if j = l then 1 else 0)) := by
  intro e
  rw [← lowerCurvature_eq_commutator I x]
  exact lowerCurvature_of_einstein_dim3 I hdim x c hE i j k l

end Taghavi.EinsteinDim3
