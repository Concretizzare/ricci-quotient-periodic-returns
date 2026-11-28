module

public import Taghavi.EinsteinDim3

/-! # Einstein in dimension 3: constant curvature for arbitrary tangent vectors

`EinsteinDim3.lowerCurvature_of_einstein_dim3` gives the curvature components in the standard
orthonormal frame. Here we extend it to **all** tangent vectors:

  `lowerCurvature I x a b c d = (c/2) (⟪a,d⟫⟪b,c⟫ - ⟪a,c⟫⟪b,d⟫)`
  (`lowerCurvature_of_einstein_dim3_vectors`), and the same for Mathlib's Levi-Civita
  curvature commutator (`commutator_of_einstein_dim3_vectors`).

Only linearity of `lowerCurvature` in its **first** slot is proved analytically (from linearity of
`first` and `second` in the first direction and in the first component slot). The other slots follow
from the three symmetries, through the generic lemma `eq_zero_of_basis`.
-/

@[expose] public section
noncomputable section

namespace Taghavi.EinsteinVectors
open Bundle FiberBundle Set Filter RicciCoordinates EinsteinDim3
open scoped Manifold ContDiff RealInnerProductSpace Topology

/-! ## Generic linear algebra: four-argument functions with the curvature symmetries -/

section Algebra
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*} [Fintype ι]

/-- Expansion in the first slot along an orthonormal basis. -/
theorem expand_first (e : OrthonormalBasis ι ℝ V) (D : V → V → V → V → ℝ)
    (hadd : ∀ a a' b c d, D (a + a') b c d = D a b c d + D a' b c d)
    (hsmul : ∀ (r : ℝ) a b c d, D (r • a) b c d = r * D a b c d) (a b c d : V) :
    D a b c d = ∑ i, ⟪e i, a⟫ * D (e i) b c d := by
  let L : V →ₗ[ℝ] ℝ :=
    { toFun := fun a => D a b c d
      map_add' := fun a a' => hadd a a' b c d
      map_smul' := fun r a => hsmul r a b c d }
  have h := congrArg L (e.sum_repr' a)
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul, L, LinearMap.coe_mk, AddHom.coe_mk] at h
  exact h.symm

/-- A function of four vectors, linear in the first slot, antisymmetric in each pair and symmetric
under the exchange of the pairs, vanishes if it vanishes on an orthonormal basis. -/
theorem eq_zero_of_basis (e : OrthonormalBasis ι ℝ V) (D : V → V → V → V → ℝ)
    (hadd : ∀ a a' b c d, D (a + a') b c d = D a b c d + D a' b c d)
    (hsmul : ∀ (r : ℝ) a b c d, D (r • a) b c d = r * D a b c d)
    (h1 : ∀ a b c d, D a b c d = -D b a c d) (h2 : ∀ a b c d, D a b c d = -D a b d c)
    (h3 : ∀ a b c d, D a b c d = D c d a b)
    (hb : ∀ i j k l, D (e i) (e j) (e k) (e l) = 0) (a b c d : V) : D a b c d = 0 := by
  have ex := expand_first e D hadd hsmul
  have s1 : ∀ a j k l, D a (e j) (e k) (e l) = 0 := fun a j k l => by
    rw [ex, Finset.sum_eq_zero fun i _ => by rw [hb, mul_zero]]
  have s2 : ∀ a b k l, D a b (e k) (e l) = 0 := fun a b k l => by
    rw [h1, ex, Finset.sum_eq_zero fun i _ => by rw [h1, s1, neg_zero, mul_zero], neg_zero]
  have s3 : ∀ a b c l, D a b c (e l) = 0 := fun a b c l => by
    rw [h3, ex, Finset.sum_eq_zero fun i _ => by rw [h3, s2, mul_zero]]
  rw [h2, h3, ex, Finset.sum_eq_zero fun i _ => by rw [h3, h2, s3, neg_zero, mul_zero], neg_zero]

end Algebra

/-! ## Second derivatives within a set: linearity -/

section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {p : E} {f g : E → ℝ}

theorem eventually_differentiableWithinAt (hf : ContDiffWithinAt ℝ ∞ f s p) (hp : p ∈ s) :
    ∀ᶠ y in 𝓝[s] p, DifferentiableWithinAt ℝ f s y := by
  have h := (hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)).eventually (by simp)
  rw [insert_eq_of_mem hp] at h
  exact h.mono fun y hy => hy.differentiableWithinAt one_ne_zero

theorem differentiableWithinAt_fderivWithin (hf : ContDiffWithinAt ℝ ∞ f s p)
    (hs : UniqueDiffOn ℝ s) (hp : p ∈ s) :
    DifferentiableWithinAt ℝ (fderivWithin ℝ f s) s p :=
  (hf.fderivWithin_right (m := 1) hs (by simp) hp).differentiableWithinAt
    one_ne_zero

theorem fderivWithin2_add (hf : ContDiffWithinAt ℝ ∞ f s p) (hg : ContDiffWithinAt ℝ ∞ g s p)
    (hs : UniqueDiffOn ℝ s) (hp : p ∈ s) :
    fderivWithin ℝ (fderivWithin ℝ (f + g) s) s p =
      fderivWithin ℝ (fderivWithin ℝ f s) s p + fderivWithin ℝ (fderivWithin ℝ g s) s p := by
  have ev : fderivWithin ℝ (f + g) s =ᶠ[𝓝[s] p] fderivWithin ℝ f s + fderivWithin ℝ g s := by
    filter_upwards [eventually_differentiableWithinAt hf hp, eventually_differentiableWithinAt hg hp,
      self_mem_nhdsWithin] with y hfy hgy hy
    exact fderivWithin_add (hs y hy) hfy hgy
  rw [ev.fderivWithin_eq_of_mem hp, fderivWithin_add (hs p hp)
    (differentiableWithinAt_fderivWithin hf hs hp) (differentiableWithinAt_fderivWithin hg hs hp)]

theorem fderivWithin2_smul (hf : ContDiffWithinAt ℝ ∞ f s p) (hs : UniqueDiffOn ℝ s) (hp : p ∈ s)
    (r : ℝ) :
    fderivWithin ℝ (fderivWithin ℝ (r • f) s) s p = r • fderivWithin ℝ (fderivWithin ℝ f s) s p := by
  have ev : fderivWithin ℝ (r • f) s =ᶠ[𝓝[s] p] r • fderivWithin ℝ f s := by
    filter_upwards [eventually_differentiableWithinAt hf hp, self_mem_nhdsWithin] with y hfy hy
    exact fderivWithin_const_smul (hs y hy) hfy r
  rw [ev.fderivWithin_eq_of_mem hp,
    fderivWithin_const_smul (hs p hp) (differentiableWithinAt_fderivWithin hf hs hp) r]

end Calculus

/-! ## Linearity of the metric two-jet in the first slots -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- On the chart domain the chart-constant extension is linear in the vector. -/
theorem extend_add_of_mem (x y : M) (hy : y ∈ (chartAt H x).source) (a a' : TangentSpace I x) :
    extend E (a + a') y = extend E a y + extend E a' y := by
  rw [extend_in_chart I x y hy, extend_in_chart I x y hy, extend_in_chart I x y hy, map_add]
  exact map_add _ _ _

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem extend_smul_of_mem (x y : M) (hy : y ∈ (chartAt H x).source) (r : ℝ)
    (a : TangentSpace I x) : extend E (r • a) y = r • extend E a y := by
  rw [extend_in_chart I x y hy, extend_in_chart I x y hy, map_smul]
  exact map_smul _ _ _

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem chart_symm_mem {x : M} {p : E} (hp : p ∈ (extChartAt I x).target) :
    (extChartAt I x).symm p ∈ (chartAt H x).source := by
  rw [← extChartAt_source I]
  exact (extChartAt I x).map_target hp

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem metricComponent_add (x : M) (a a' b : TangentSpace I x) :
    metricComponent I x (a + a') b =ᶠ[𝓝[range I] extChartAt I x x]
      metricComponent I x a b + metricComponent I x a' b := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with p hp
  simp only [metricComponent, Function.comp_apply, Pi.add_apply,
    extend_add_of_mem I x _ (chart_symm_mem I hp), inner_add_left]

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem metricComponent_smul (x : M) (r : ℝ) (a b : TangentSpace I x) :
    metricComponent I x (r • a) b =ᶠ[𝓝[range I] extChartAt I x x]
      r • metricComponent I x a b := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with p hp
  simp only [metricComponent, Function.comp_apply, Pi.smul_apply,
    extend_smul_of_mem I x _ (chart_symm_mem I hp), real_inner_smul_left, smul_eq_mul]

theorem chart_center_mem (x : M) : extChartAt I x x ∈ range I := ⟨_, rfl⟩

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem first_add_dir (x : M) (u u' a b : TangentSpace I x) :
    first I x (u + u') a b = first I x u a b + first I x u' a b := by
  simp only [first, map_add]

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem first_smul_dir (x : M) (r : ℝ) (u a b : TangentSpace I x) :
    first I x (r • u) a b = r * first I x u a b := by
  simp only [first, map_smul, smul_eq_mul]

theorem first_add_comp (x : M) (u a a' b : TangentSpace I x) :
    first I x u (a + a') b = first I x u a b + first I x u a' b := by
  have hp := chart_center_mem I x
  have hd := fun c : TangentSpace I x =>
    (smooth_metricComponent I x c b).differentiableWithinAt (by simp)
  unfold first
  rw [(metricComponent_add I x a a' b).fderivWithin_eq_of_mem hp,
    fderivWithin_add (I.uniqueDiffOn _ hp) (hd a) (hd a')]
  rfl

theorem first_smul_comp (x : M) (r : ℝ) (u a b : TangentSpace I x) :
    first I x u (r • a) b = r * first I x u a b := by
  have hp := chart_center_mem I x
  unfold first
  rw [(metricComponent_smul I x r a b).fderivWithin_eq_of_mem hp,
    fderivWithin_const_smul (I.uniqueDiffOn _ hp)
      ((smooth_metricComponent I x a b).differentiableWithinAt (by simp)) r]
  rfl

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem second_add_dir (x : M) (u u' v a b : TangentSpace I x) :
    second I x (u + u') v a b = second I x u v a b + second I x u' v a b := by
  simp only [second, map_add, ContinuousLinearMap.add_apply]

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem second_smul_dir (x : M) (r : ℝ) (u v a b : TangentSpace I x) :
    second I x (r • u) v a b = r * second I x u v a b := by
  simp only [second, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem second_add_comp (x : M) (u v a a' b : TangentSpace I x) :
    second I x u v (a + a') b = second I x u v a b + second I x u v a' b := by
  have hp := chart_center_mem I x
  unfold second
  rw [((metricComponent_add I x a a' b).fderivWithin' subset_rfl).fderivWithin_eq_of_mem hp,
    fderivWithin2_add (smooth_metricComponent I x a b) (smooth_metricComponent I x a' b)
      I.uniqueDiffOn hp]
  rfl

theorem second_smul_comp (x : M) (r : ℝ) (u v a b : TangentSpace I x) :
    second I x u v (r • a) b = r * second I x u v a b := by
  have hp := chart_center_mem I x
  unfold second
  rw [((metricComponent_smul I x r a b).fderivWithin' subset_rfl).fderivWithin_eq_of_mem hp,
    fderivWithin2_smul (smooth_metricComponent I x a b) I.uniqueDiffOn hp r]
  rfl

theorem christoffel_add_left (x : M) (a a' b c : TangentSpace I x) :
    christoffel I x (a + a') b c = christoffel I x a b c + christoffel I x a' b c := by
  simp only [christoffel, first_add_dir, first_add_comp]
  ring

theorem christoffel_smul_left (x : M) (r : ℝ) (a b c : TangentSpace I x) :
    christoffel I x (r • a) b c = r * christoffel I x a b c := by
  simp only [christoffel, first_smul_dir, first_smul_comp]
  ring

/-! ## Linearity of the lowered curvature in the first slot -/

theorem lowerCurvature_add_left (x : M) (a a' b c d : TangentSpace I x) :
    lowerCurvature I x (a + a') b c d = lowerCurvature I x a b c d + lowerCurvature I x a' b c d := by
  simp only [lowerCurvature, second_add_dir, second_add_comp, christoffel_add_left, add_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem lowerCurvature_smul_left (x : M) (r : ℝ) (a b c d : TangentSpace I x) :
    lowerCurvature I x (r • a) b c d = r * lowerCurvature I x a b c d := by
  simp only [lowerCurvature, second_smul_dir, second_smul_comp, christoffel_smul_left,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-! ## Einstein in dimension 3: constant curvature on all vectors -/

/-- **Einstein ⇒ constant curvature `c/2` at the point, in dimension 3, for all vectors.** -/
theorem lowerCurvature_of_einstein_dim3_vectors (hdim : Module.finrank ℝ E = 3) (x : M) (c : ℝ)
    (hE : RicciTensor.metricRicci I x = c • innerₗ (TangentSpace I x))
    (a b k d : TangentSpace I x) :
    lowerCurvature I x a b k d = c / 2 * (⟪a, d⟫ * ⟪b, k⟫ - ⟪a, k⟫ * ⟪b, d⟫) := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have h := eq_zero_of_basis e
    (fun a b k d => lowerCurvature I x a b k d - c / 2 * (⟪a, d⟫ * ⟪b, k⟫ - ⟪a, k⟫ * ⟪b, d⟫))
    (fun a a' b k d => by simp only [lowerCurvature_add_left, inner_add_left]; ring)
    (fun r a b k d => by simp only [lowerCurvature_smul_left, real_inner_smul_left]; ring)
    (fun a b k d => by rw [lowerCurvature_antisymm_left I x a b]; ring)
    (fun a b k d => by rw [lowerCurvature_antisymm_right I x a b k d]; ring)
    (fun a b k d => by
      rw [lowerCurvature_pair I x a b k d, real_inner_comm b k, real_inner_comm a d,
        real_inner_comm a k, real_inner_comm b d]
      ring)
    (fun i j k l => by
      have h := lowerCurvature_of_einstein_dim3 I hdim x c hE i j k l
      simp only at h ⊢
      rw [h]
      simp only [e, orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ (TangentSpace I x)).orthonormal]
      ring)
    a b k d
  linarith

/-- **Einstein ⇒ constant curvature `c/2`, in dimension 3, for Mathlib's Levi-Civita curvature
commutator and all tangent vectors.** -/
theorem commutator_of_einstein_dim3_vectors (hdim : Module.finrank ℝ E = 3) (x : M) (c : ℝ)
    (hE : RicciTensor.metricRicci I x = c • innerₗ (TangentSpace I x))
    (a b k d : TangentSpace I x) :
    ⟪d, RicciTensor.commutator I (extend E a) (extend E b) (extend E k) x⟫ =
      c / 2 * (⟪a, d⟫ * ⟪b, k⟫ - ⟪a, k⟫ * ⟪b, d⟫) := by
  rw [← lowerCurvature_eq_commutator I x]
  exact lowerCurvature_of_einstein_dim3_vectors I hdim x c hE a b k d

/-- Constant sectional curvature `κ` for the metric of the instance, on all vectors. -/
def HasConstantCurvature (κ : ℝ) : Prop :=
  ∀ (x : M) (a b k d : TangentSpace I x),
    lowerCurvature I x a b k d = κ * (⟪a, d⟫ * ⟪b, k⟫ - ⟪a, k⟫ * ⟪b, d⟫)

/-- A global Einstein constant `c` in dimension 3 gives constant curvature `c/2`. -/
theorem hasConstantCurvature_of_einstein (hdim : Module.finrank ℝ E = 3) (c : ℝ)
    (hE : ∀ x : M, RicciTensor.metricRicci I x = c • innerₗ (TangentSpace I x)) :
    HasConstantCurvature I (M := M) (c / 2) :=
  fun x => lowerCurvature_of_einstein_dim3_vectors I hdim x c (hE x)

end Taghavi.EinsteinVectors
