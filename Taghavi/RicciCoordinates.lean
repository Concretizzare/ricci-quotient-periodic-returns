module

public import Taghavi.RicciTensor

/-!
# Ricci components from the metric in the preferred chart

The coordinate expression uses second derivatives of the metric and products
of Christoffel symbols of the first kind. Derivatives are taken within the
range of the model with corners. At the base point we contract in an
orthonormal frame, so the inverse metric in the contracted indices is the identity.
-/

@[expose] public section
noncomputable section

namespace Taghavi.RicciCoordinates
open Bundle FiberBundle Set
open scoped Manifold ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Metric component in the chart at `x`, in the extensions with constant
coordinates of the two prescribed tangent vectors. -/
def metricComponent (x : M) (a b : TangentSpace I x) : E → ℝ :=
  (fun y => inner ℝ (extend E a y) (extend E b y)) ∘ (extChartAt I x).symm

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem metricComponent_swap (x : M) (a b : TangentSpace I x) :
    metricComponent I x a b = metricComponent I x b a := by
  funext p
  exact real_inner_comm _ _

omit [FiniteDimensional ℝ E] in
theorem smooth_metricComponent (x : M) (a b : TangentSpace I x) :
    ContDiffWithinAt ℝ ∞ (metricComponent I x a b) (range I) (extChartAt I x x) := by
  apply contMDiffWithinAt_iff_contDiffWithinAt.mp
  apply contMDiffAt_iff_source.mp
  exact ContMDiffAt.inner_bundle (IB := I) (F := E) (E := (TangentSpace I : M → Type _))
    (b := fun y : M => y) (v := extend E a) (w := extend E b) (contMDiffAt_extend I E a) (contMDiffAt_extend I E b)

/-- Differential of the chart, transporting tangent directions into the model vector space. -/
def coord (x : M) : TangentSpace I x →L[ℝ] E :=
  mfderiv I 𝓘(ℝ, E) (extChartAt I x) x

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A chart-constant vector field is the derivative of the inverse chart on
the coordinate vector. This also identifies the frame used in the metric coefficients. -/
theorem extend_in_chart (x y : M) (hy : y ∈ (chartAt H x).source) (v : TangentSpace I x) :
    extend E v y = mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) (extChartAt I x y)
      (coord I x v) := by
  let t := trivializationAt E (TangentSpace I : M → Type _) x
  have hy' : y ∈ t.baseSet := by simpa [t] using hy
  have hx' : x ∈ t.baseSet := mem_baseSet_trivializationAt' _
  rw [← TangentBundle.symmL_trivializationAt (I := I) hy, coord,
    ← TangentBundle.continuousLinearMapAt_trivializationAt (I := I) (mem_chart_source H x)]
  change t.symm y (t ⟨x, v⟩).2 = t.symmL ℝ y (t.continuousLinearMapAt ℝ x v)
  rw [t.symmL_apply hy', t.continuousLinearMapAt_apply_of_mem ℝ hx']

/-- First derivative in a coordinate direction of one coefficient of the metric. -/
def first (x : M) (u a b : TangentSpace I x) : ℝ :=
  fderivWithin ℝ (metricComponent I x a b) (range I) (extChartAt I x x) (coord I x u)

/-- Second derivative in two coordinate directions of one coefficient of the metric. -/
def second (x : M) (u v a b : TangentSpace I x) : ℝ :=
  fderivWithin ℝ (fderivWithin ℝ (metricComponent I x a b) (range I)) (range I)
    (extChartAt I x x) (coord I x u) (coord I x v)

omit [FiniteDimensional ℝ E] in
theorem second_swap_directions (x : M) (u v a b : TangentSpace I x) :
    second I x u v a b = second I x v u a b := by
  have hmem : extChartAt I x x ∈ range I := ⟨_, rfl⟩
  apply (smooth_metricComponent I x a b).isSymmSndFDerivWithinAt
    (by simp) I.uniqueDiffOn (I.range_subset_closure_interior hmem) hmem

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem second_swap_components (x : M) (u v a b : TangentSpace I x) :
    second I x u v a b = second I x u v b a := by
  unfold second
  rw [metricComponent_swap I x a b]

/-- The Christoffel symbol of the first kind in a constant coordinate frame. -/
def christoffel (x : M) (a b c : TangentSpace I x) : ℝ :=
  (first I x a b c + first I x b a c - first I x c a b) / 2

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem christoffel_swap (x : M) (a b c : TangentSpace I x) :
    christoffel I x a b c = christoffel I x b a c := by
  have last : first I x c a b = first I x c b a := by
    unfold first
    rw [metricComponent_swap I x a b]
  unfold christoffel
  rw [last, add_comm (first I x a b c)]

/-- Lowered Riemann curvature component with convention `⟪d,R(a,b)c⟫`. -/
def lowerCurvature (x : M) (a b c d : TangentSpace I x) : ℝ :=
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  (second I x a c b d + second I x b d a c - second I x a d b c - second I x b c a d) / 2 +
    ∑ i, (christoffel I x a c (e i) * christoffel I x b d (e i) -
      christoffel I x a d (e i) * christoffel I x b c (e i))

/-- The two diagonal curvature components agree term by term. -/
theorem lowerCurvature_diagonal_swap (x : M) (w u v : TangentSpace I x) :
    lowerCurvature I x w u v w = lowerCurvature I x w v u w := by
  simp only [lowerCurvature]
  apply congrArg₂ (· + ·)
  · rw [second_swap_components I x w w u v, second_swap_directions I x u v w w,
      second_swap_components I x w v u w, second_swap_components I x w u v w,
      second_swap_directions I x u w w v, second_swap_directions I x v w w u]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [christoffel_swap I x u w, christoffel_swap I x v w, christoffel_swap I x u v]
    ring

/-- The Ricci tensor computed by the metric-derivative formula in the
preferred coordinates, contracted at the point in an orthonormal basis. -/
def coordinateRicci (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  e.toBasis.constr ℝ fun j => e.toBasis.constr ℝ fun k => ∑ i, lowerCurvature I x (e i) (e j) (e k) (e i)

theorem coordinateRicci_isSymm (x : M) : (coordinateRicci I x).IsSymm := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  apply (LinearMap.BilinForm.isSymm_iff_basis e.toBasis).2
  intro j k
  dsimp only [e]
  simp only [coordinateRicci, Module.Basis.constr_basis]
  apply Finset.sum_congr rfl
  intro i _
  exact lowerCurvature_diagonal_swap I x (e i) (e j) (e k)

/-- For a preferred orthonormal frame, checking the coordinate curvature
identity on its lowered coefficients identifies the two bilinear forms.
Neither the Ricci tensors nor their traces occur in the hypothesis. -/
theorem coordinateRicci_eq_metricRicci (x : M)
    (components : ∀ a b c d : TangentSpace I x,
      lowerCurvature I x a b c d = ⟪d, RicciTensor.commutator I
        (extend E a) (extend E b) (extend E c) x⟫) :
    coordinateRicci I x = RicciTensor.metricRicci I x := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  apply e.toBasis.ext
  intro j
  apply e.toBasis.ext
  intro k
  change (coordinateRicci I x) (e.toBasis j) (e.toBasis k) = LinearMap.trace ℝ _
    (RicciTensor.operatorInFrame I x e.toBasis (e.toBasis j) (e.toBasis k))
  rw [LinearMap.trace_eq_sum_inner _ e]
  dsimp only [e]
  simp only [coordinateRicci, RicciTensor.operatorInFrame, Module.Basis.constr_basis]
  apply Finset.sum_congr rfl
  intro i _
  change lowerCurvature I x (e i) (e j) (e k) (e i) =
    inner ℝ (e i) ((e.toBasis.constr ℝ _) (e.toBasis i))
  rw [Module.Basis.constr_basis]
  exact components _ _ _ _

end Taghavi.RicciCoordinates
