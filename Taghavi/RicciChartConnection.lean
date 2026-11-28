module

public import Taghavi.RicciCoordinates
public import Taghavi.Musical
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Coordinate fields and the Levi-Civita connection -/

@[expose] public section
noncomputable section

namespace Taghavi.RicciCoordinates
open Bundle FiberBundle Set VectorField Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E]

/-- All fields obtained by extension in the same tangent chart commute on
the chart domain. -/
theorem bracket_extend (x y : M) (hy : y ∈ (chartAt H x).source) (a b : TangentSpace I x) :
    mlieBracket I (extend E a) (extend E b) y = 0 := by
  let F := extChartAt I x
  let V (v : TangentSpace I x) : ∀ p : E, TangentSpace 𝓘(ℝ, E) p := fun _ => coord I x v
  have loc (v : TangentSpace I x) :
      mpullback I 𝓘(ℝ, E) F (V v) =ᶠ[𝓝 y] (extend E (E := TangentSpace I) v) := by
    filter_upwards [(chartAt H x).open_source.mem_nhds hy] with z hz
    have hz' : z ∈ (extChartAt I x).source := by simpa using hz
    change (mfderiv I 𝓘(ℝ, E) (extChartAt I x) z).inverse (coord I x v) =
      extend E (E := TangentSpace I) v z
    apply (isInvertible_mfderiv_extChartAt hz').inverse_apply_eq.mpr
    rw [extend_in_chart I x z hz v]
    have hc := DFunLike.congr_fun (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hz')
      (coord I x v)
    exact hc.symm
  have hd (v : TangentSpace I x) : MDiffAt (T% (V v)) (F y) :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω))).mpr contDiffAt_const).mdifferentiableAt one_ne_zero
  let : IsManifold I (minSmoothness ℝ 2) M := by simpa using (inferInstance : IsManifold I 2 M)
  rw [← (loc a).mlieBracket_vectorField_eq (I := I) (loc b),
    ← mpullback_mlieBracket (hd a) (hd b) (contMDiffAt_extChartAt' (n := ∞) hy) (by simp)]
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin_univ]
  simp [V, lieBracket_eq, mpullback_apply]

omit [FiniteDimensional ℝ E] in
/-- Differentiating a scalar field in a chart-constant tangent direction is
ordinary differentiation of its coordinate representative. -/
theorem mfderiv_extend (x y : M) (hy : y ∈ (chartAt H x).source) (a : TangentSpace I x)
    (f : M → ℝ) (hf : MDiffAt f y) :
    mfderiv I 𝓘(ℝ) f y (extend E a y) =
      fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x y) (coord I x a) := by
  let F := extChartAt I x
  have hy' : y ∈ F.source := by simpa [F] using hy
  have hmem := F.map_source hy'
  have hc := mfderiv_comp_mfderivWithin_of_eq hf
    (mdifferentiableWithinAt_extChartAt_symm hmem)
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (I.uniqueDiffOn _ ⟨_, rfl⟩)) (F.left_inv hy')
  rw [extend_in_chart I x y hy a]
  rw [mfderivWithin_eq_fderivWithin] at hc
  exact (DFunLike.congr_fun hc (coord I x a)).symm

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- At the chart center the Christoffel coefficient of the first kind is
the metric pairing of Mathlib's Levi-Civita derivative of coordinate fields. -/
theorem christoffel_eq_leviCivita (x : M) (a b c : TangentSpace I x) :
    christoffel I x a b c =
      inner ℝ (CovariantDerivative.leviCivitaConnection I M (extend E b) x a) c := by
  have hx := mem_chart_source H x
  have g (a b : TangentSpace I x) : MDiffAt (fun y => inner ℝ (extend E a y) (extend E b y)) x :=
    MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := (TangentSpace I : M → Type _))
      (b := fun y : M => y) (v := extend E a) (w := extend E b)
      (mdifferentiableAt_extend I E a) (mdifferentiableAt_extend I E b)
  have d (u a b : TangentSpace I x) :
      first I x u a b = mfderiv I 𝓘(ℝ) (fun y => inner ℝ (extend E a y) (extend E b y)) x u := by
    simpa only [first, metricComponent, extend_apply_self] using (mfderiv_extend I x x hx u _ (g a b)).symm
  have K := CovariantDerivative.leviCivitaConnection_apply_inner I
    (mdifferentiableAt_extend I E a) (mdifferentiableAt_extend I E b) (mdifferentiableAt_extend I E c)
  simp only [bracket_extend I x x hx, inner_zero_right, sub_zero, add_zero, extend_apply_self] at K
  rw [christoffel, d, d, d, K]
  have hcomm : (fun y => inner ℝ (extend E a y) (extend E c y)) =
      (fun y => inner ℝ (extend E c y) (extend E a y)) := funext (fun _ => real_inner_comm _ _)
  rw [hcomm]
  rfl

/-- The first-kind Christoffel coefficient as a function on a fixed chart,
including its neighboring values. -/
def chartChristoffel (x : M) (a b c : TangentSpace I x) (p : E) : ℝ :=
  let D (u v w : TangentSpace I x) := fderivWithin ℝ (metricComponent I x v w)
    (range I) p (coord I x u)
  (D a b c + D b a c - D c a b) / 2

/-- First-kind coefficients in neighboring coordinates compute the pairings
with the Levi-Civita connection throughout some neighborhood of the center. -/
theorem eventually_christoffel_eq (x : M) (a b c : TangentSpace I x) :
    ∀ᶠ y in 𝓝 x, chartChristoffel I x a b c (extChartAt I x y) =
      inner ℝ (CovariantDerivative.leviCivitaConnection I M (extend E b) y (extend E a y))
        (extend E c y) := by
  have hD (v : TangentSpace I x) : ∀ᶠ y in 𝓝 x, MDiffAt (T% (extend E v)) y := by
    have h := contMDiffAt_extend (k := (1 : ℕ∞ω)) I E v
    exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h).mono
      fun _ hy => hy.mdifferentiableAt one_ne_zero
  filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x), hD a, hD b, hD c]
    with y hy ha hb hc
  have D (v w u : TangentSpace I x) (hw : MDiffAt (T% (extend E w)) y)
      (hu : MDiffAt (T% (extend E u)) y) :
      fderivWithin ℝ (metricComponent I x w u) (range I) (extChartAt I x y) (coord I x v) =
      d% (fun z => inner ℝ (extend E w z) (extend E u z)) y (extend E v y) := by
    have hg := MDifferentiableAt.inner_bundle (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) (b := fun z : M => z)
      (v := extend E w) (w := extend E u) hw hu
    exact (mfderiv_extend I x y hy v _ hg).symm
  have hk := CovariantDerivative.leviCivitaConnection_apply_inner I ha hb hc
  simp only [bracket_extend I x y hy, inner_zero_right, sub_zero, add_zero] at hk
  simp only [chartChristoffel]
  rw [D a b c hb hc, D b a c ha hc, D c a b ha hb, hk]
  have hcomm : (fun z => inner ℝ (extend E a z) (extend E c z)) =
      (fun z => inner ℝ (extend E c z) (extend E a z)) := funext (fun _ => real_inner_comm _ _)
  rw [hcomm]

omit [FiniteDimensional ℝ E] in
/-- The coordinate Christoffel coefficient is smooth in the chart at its center. -/
theorem chartChristoffel_smooth (x : M) (a b c : TangentSpace I x) :
    ContDiffWithinAt ℝ ∞ (chartChristoffel I x a b c) (range I) (extChartAt I x x) := by
  have hmem : extChartAt I x x ∈ range I := ⟨_, rfl⟩
  have D (u v w : TangentSpace I x) : ContDiffWithinAt ℝ ∞
      (fun p => fderivWithin ℝ (metricComponent I x v w) (range I) p (coord I x u))
      (range I) (extChartAt I x x) :=
    ((smooth_metricComponent I x v w).fderivWithin_right I.uniqueDiffOn (by simp) hmem).clm_apply
      contDiffWithinAt_const
  exact (((D a b c).add (D b a c)).sub (D c a b)).div_const 2

/-- Smoothness of the Levi-Civita derivative of two local coordinate fields at
the frame center. Recover the field from its smooth first-kind coefficients by
raising an index with the metric. -/
theorem smooth_cov_extend (x : M) (a b : TangentSpace I x) :
    CMDiffAt ∞ (T% (fun y : M => CovariantDerivative.leviCivitaConnection I M (extend E b) y
      (extend E a y))) x := by
  let S (y : M) := CovariantDerivative.leviCivitaConnection I M (extend E b) y (extend E a y)
  let α (y : M) := Musical.riesz I y (S y)
  let t := trivializationAt E (TangentSpace I : M → Type _) x
  have hα : ContMDiffAt I (Cotangent.BundleModel I) ∞
      (fun y : M => (⟨y, α y⟩ : Cotangent.BundleSpace I M)) x := by
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt, contDiffWithinAt_clm_apply]
    intro v
    let c : TangentSpace I x := v
    have hc : coord I x c = v := by rw [coord, mfderiv_extChartAt_self]; rfl
    have htt : x ∈ t.baseSet := mem_baseSet_trivializationAt' _
    have hv (z : M) (hz : z ∈ t.baseSet) : t.symmL ℝ z v = extend E c z := by
      rw [← hc]
      rw [t.symmL_apply hz, coord, ← TangentBundle.continuousLinearMapAt_trivializationAt
        (I := I) (mem_chart_source H x)]
      change t.symm z (t.continuousLinearMapAt ℝ x c) = t.symm z (t ⟨x, c⟩).2
      rw [t.continuousLinearMapAt_apply_of_mem ℝ htt]
    apply (chartChristoffel_smooth I x a b c).congr_of_eventuallyEq_of_mem _ (mem_range_self _)
    have hnear := (continuousAt_extChartAt_symm (I := I) x).tendsto
    rw [extChartAt_to_inv] at hnear
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x,
      (hnear.eventually (eventually_christoffel_eq I x a b c)).filter_mono nhdsWithin_le_nhds]
      with p hp he
    rw [(extChartAt I x).right_inv hp] at he
    rw [he]
    let z := (extChartAt I x).symm p
    have hz : z ∈ t.baseSet := by simpa [z,t] using (extChartAt I x).map_target hp
    change (ContinuousLinearMap.inCoordinates E (TangentSpace I : M → Type _) ℝ (Trivial M ℝ)
      x z x z (α z)) v = inner ℝ (S z) (extend E c z)
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
    rw [hv z hz]
    simp [α, Musical.riesz]
  have hh := (Musical.contMDiff_sharp (n := ∞) (M := M) I).contMDiffAt.comp x hα
  exact hh.congr_of_eventuallyEq <| Eventually.of_forall fun y => by
    change (⟨y, S y⟩ : TangentBundle I M) = ⟨y, (Musical.riesz I y).symm (α y)⟩
    exact congrArg (TotalSpace.mk y) ((Musical.riesz I y).symm_apply_apply (S y)).symm

omit [FiniteDimensional ℝ E] in
/-- The derivative of a first-kind coefficient is the corresponding
combination of second derivatives of metric components. -/
theorem derivative_chartChristoffel (x : M) (u a b c : TangentSpace I x) :
    fderivWithin ℝ (chartChristoffel I x a b c) (range I) (extChartAt I x x) (coord I x u) =
      (second I x u a b c + second I x u b a c - second I x u c a b) / 2 := by
  let p := extChartAt I x x
  let s := range I
  have hp : p ∈ s := ⟨_, rfl⟩
  have huniq := I.uniqueDiffOn p hp
  let L (v w : TangentSpace I x) := fderivWithin ℝ (metricComponent I x v w) s
  let D (v w z : TangentSpace I x) := fun q => L w z q (coord I x v)
  let A (v w z : TangentSpace I x) :=
    (ContinuousLinearMap.apply ℝ ℝ (coord I x v)).comp (fderivWithin ℝ (L w z) s p)
  have hd (v w z : TangentSpace I x) : HasFDerivWithinAt (D v w z) (A v w z) s p :=
    (ContinuousLinearMap.apply ℝ ℝ (coord I x v)).hasFDerivAt.comp_hasFDerivWithinAt p
      (((smooth_metricComponent I x w z).fderivWithin_right (m := (1 : ℕ∞ω))
        I.uniqueDiffOn (by simp) hp).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have he := ((((hd a b c).add (hd b a c)).sub (hd c a b)).mul_const (2 : ℝ)⁻¹).fderivWithin huniq
  change fderivWithin ℝ (fun q => (D a b c q + D b a c q - D c a b q) / 2) s p _ = _
  simp only [div_eq_mul_inv]
  simpa [A, L, second, p, s, mul_comm] using DFunLike.congr_fun he (coord I x u)

/-- The derivative of a first-kind coefficient separates into the iterated
Levi-Civita derivative and a product of two covariant derivatives. -/
theorem derivative_christoffel_metric (x : M) (u a b c : TangentSpace I x) :
    fderivWithin ℝ (chartChristoffel I x a b c) (range I) (extChartAt I x x) (coord I x u) =
    let cov := CovariantDerivative.leviCivitaConnection I M
    inner ℝ (cov (fun y => cov (extend E b) y (extend E a y)) x u) c +
      inner ℝ (cov (extend E b) x a) (cov (extend E c) x u) := by
  let S (y : M) := CovariantDerivative.leviCivitaConnection I M (extend E b) y (extend E a y)
  let f (y : M) := inner ℝ (S y) (extend E c y)
  let p := extChartAt I x x
  have hmem : p ∈ range I := ⟨_, rfl⟩
  have hs := (smooth_cov_extend I x a b).mdifferentiableAt (by simp)
  have hc := mdifferentiableAt_extend I E c
  have hcomp := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I (M := M)).isMetricCompatible
  have h := hcomp.mvfderiv_inner_eq (extend E u) hs hc
  have hf : MDiffAt f x := MDifferentiableAt.inner_bundle (IB := I) (F := E)
    (E := (TangentSpace I : M → Type _)) (b := fun z : M => z) (v := S) (w := extend E c) hs hc
  have eqn : chartChristoffel I x a b c =ᶠ[𝓝[range I] p] f ∘ (extChartAt I x).symm := by
    have hnear := (continuousAt_extChartAt_symm (I := I) x).tendsto
    rw [extChartAt_to_inv] at hnear
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x,
      (hnear.eventually (eventually_christoffel_eq I x a b c)).filter_mono nhdsWithin_le_nhds]
      with q hq he
    rwa [(extChartAt I x).right_inv hq] at he
  rw [eqn.fderivWithin_eq (eqn.self_of_nhdsWithin hmem),
    ← mfderiv_extend I x x (mem_chart_source H x) u f hf]
  change mvfderiv I f x (extend E u x) = _ at h
  simp only [extend_apply_self] at h ⊢
  exact h

/-- The metric two-jet formula equals the fully lowered commutator of
Mathlib's Levi-Civita connection, without curvature or tensoriality hypotheses. -/
theorem lowerCurvature_eq_commutator (x : M) (a b c d : TangentSpace I x) :
    lowerCurvature I x a b c d = inner ℝ d (RicciTensor.commutator I
      (extend E a) (extend E b) (extend E c) x) := by
  let cov := CovariantDerivative.leviCivitaConnection I M
  let Γ (j k : TangentSpace I x) := cov (extend E k) x j
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have product (j k l m : TangentSpace I x) :
      (∑ i, christoffel I x j k (e i) * christoffel I x l m (e i)) = inner ℝ (Γ j k) (Γ l m) := by
    rw [← e.sum_inner_mul_inner (Γ j k) (Γ l m)]
    apply Finset.sum_congr rfl
    intro i _
    rw [christoffel_eq_leviCivita, christoffel_eq_leviCivita, real_inner_comm (e i) (Γ l m)]
  have da := (derivative_chartChristoffel I x a b c d).symm.trans
    (derivative_christoffel_metric I x a b c d)
  have db := (derivative_chartChristoffel I x b a c d).symm.trans
    (derivative_christoffel_metric I x b a c d)
  rw [second_swap_directions I x b a c d] at db
  simp only [lowerCurvature, Finset.sum_sub_distrib, RicciTensor.commutator,
    bracket_extend I x x (mem_chart_source H x), map_zero, sub_zero, extend_apply_self]
  rw [product a c b d, product a d b c, real_inner_comm _ d, inner_sub_left,
    real_inner_comm (Γ b c) (Γ a d)]
  dsimp only [Γ, cov] at *
  linarith only [da,db]

/-- The two constructions compute identical Ricci forms. -/
theorem coordinateRicci_eq_leviCivitaRicci (x : M) :
    coordinateRicci I x = RicciTensor.metricRicci I x :=
  coordinateRicci_eq_metricRicci I x (lowerCurvature_eq_commutator I x)

/-- The Ricci form computed from the Levi-Civita commutator is symmetric. -/
theorem leviCivitaRicci_isSymm (x : M) : (RicciTensor.metricRicci I x).IsSymm := by
  rw [← coordinateRicci_eq_leviCivitaRicci I x]
  exact coordinateRicci_isSymm I x

/-- The lowered coordinate curvature has the Riemann pair-interchange symmetry. -/
theorem lowerCurvature_pairInterchange (x : M) (a b c d : TangentSpace I x) :
    lowerCurvature I x a b c d = lowerCurvature I x c d a b := by
  simp only [lowerCurvature]
  apply congrArg₂ (· + ·)
  · simp only [second_swap_directions, second_swap_components]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    simp only [christoffel_swap]
    ring

/-- The original commutators of the four coordinate fields exchange pairs. -/
theorem commutator_pairInterchange (x : M) : RicciTensor.PairInterchangeAt I x := by
  intro a b c d
  exact (lowerCurvature_eq_commutator I x a b c d).symm.trans
    ((lowerCurvature_pairInterchange I x a b c d).trans (lowerCurvature_eq_commutator I x c d a b))

end Taghavi.RicciCoordinates
