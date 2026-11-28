module

public import Taghavi.RicciIntrinsic
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Smoothness of the Levi-Civita connection and of the Ricci section -/

@[expose] public section
noncomputable section

namespace Taghavi.RicciSmooth
open Bundle FiberBundle Set Filter VectorField
open scoped Manifold ContDiff Topology

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "act" => RicciIntrinsic.act I

theorem nearDiff {X : (∀ y : M, TangentSpace I y)} {x : M} (hX : CMDiffAt ∞ (T% X) x) :
    ∀ᶠ y in 𝓝 x, MDiffAt (T% X) y :=
  ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hX.of_le (by simp))).mono
    fun _ h => h.mdifferentiableAt one_ne_zero

theorem nearScalarDiff {f : M → ℝ} {x : M} (hf : CMDiffAt ∞ f x) :
    ∀ᶠ y in 𝓝 x, MDiffAt f y :=
  ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hf.of_le (by simp))).mono
    fun _ h => h.mdifferentiableAt one_ne_zero

theorem smooth_act {X : (∀ y : M, TangentSpace I y)} {f : M → ℝ} {x : M}
    (hX : CMDiffAt ∞ (T% X) x) (hf : CMDiffAt ∞ f x) :
    CMDiffAt ∞ (act X f) x := RicciIntrinsic.smooth_act I hX hf

variable [FiniteDimensional ℝ E]

theorem smooth_bracket {X Y : (∀ y : M, TangentSpace I y)} {x : M}
    (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x) :
    CMDiffAt ∞ (T% (mlieBracket I X Y)) x := by
  have : IsManifold I ((⊤ : ℕ∞) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : IsManifold I (minSmoothness ℝ 2) M := by simpa using (inferInstance : IsManifold I 2 M)
  exact ContMDiffAt.mlieBracket_vectorField (m := ⊤) (n := ⊤) hX hY (by simp)

/-- `[Y, f W]` near `x`, by the product rule at every nearby point. -/
private theorem bracket_smul_near {Y W : (∀ y : M, TangentSpace I y)} {f : M → ℝ} {x : M}
    (hW : CMDiffAt ∞ (T% W) x) (hf : CMDiffAt ∞ f x) :
    mlieBracket I Y (f • W) =ᶠ[𝓝 x] (act Y f • W + f • mlieBracket I Y W) := by
  filter_upwards [nearDiff I hW, nearScalarDiff I hf] with y hy hfy
  rw [mlieBracket_smul_right hfy hy]
  rfl

/-- `[X, [Y, f W]]` at `x`, expanded. -/
private theorem double_bracket {X Y W : (∀ y : M, TangentSpace I y)} {f : M → ℝ} {x : M}
    (hY : CMDiffAt ∞ (T% Y) x) (hW : CMDiffAt ∞ (T% W) x) (hf : CMDiffAt ∞ f x) :
    mlieBracket I X (mlieBracket I Y (f • W)) x =
      act X (act Y f) x • W x + act Y f x • mlieBracket I X W x +
        (act X f x • mlieBracket I Y W x + f x • mlieBracket I X (mlieBracket I Y W) x) := by
  have hYf := smooth_act I hY hf
  have hYW := smooth_bracket I hY hW
  rw [Filter.EventuallyEq.mlieBracket_vectorField_eq (EventuallyEq.refl _ X)
    (bracket_smul_near I hW hf)]
  rw [mlieBracket_add_right ((hYf.smul_section hW).mdifferentiableAt (by simp))
    ((hf.smul_section hYW).mdifferentiableAt (by simp))]
  rw [mlieBracket_smul_right (hYf.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp)),
    mlieBracket_smul_right (hf.mdifferentiableAt (by simp)) (hYW.mdifferentiableAt (by simp))]
  rfl

/-- A Lie bracket acts on scalars as the commutator of the two derivations.
Proof: expand the Leibniz (Jacobi) identity of Mathlib on `X, Y, f • W` by the
product rule and compare with the identity on `X, Y, W`. -/
theorem bracketActsOnScalars : RicciIntrinsic.BracketActsOnScalars I (M := M) := by
  intro X Y f x hX hY hf
  have : IsManifold I (minSmoothness ℝ 3) M := by
    simpa using (inferInstance : IsManifold I 3 M)
  set a := act X (act Y f) x - act Y (act X f) x - act (mlieBracket I X Y) f x with ha
  have key (w : TangentSpace I x) : a • w = 0 := by
    let W := extend E w
    have hW : CMDiffAt ∞ (T% W) x := contMDiffAt_extend I E w
    have hfW : CMDiffAt ∞ (T% (f • W)) x := hf.smul_section hW
    have two {Z : (∀ y : M, TangentSpace I y)} (hZ : CMDiffAt ∞ (T% Z) x) :
        CMDiffAt (minSmoothness ℝ 2) (T% Z) x := hZ.of_le (by simp)
    have L1 := leibniz_identity_mlieBracket_apply (two hX) (two hY) (two hfW)
    have L2 := leibniz_identity_mlieBracket_apply (two hX) (two hY) (two hW)
    rw [double_bracket I hY hW hf, double_bracket I hX hW hf,
      mlieBracket_smul_right (hf.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp))]
      at L1
    have hw : W x = w := extend_apply_self _ _
    have e : d% f x (mlieBracket I X Y x) = act (mlieBracket I X Y) f x := rfl
    rw [hw, e] at L1
    rw [ha, sub_smul, sub_smul]
    linear_combination (norm := module) L1 - f x • L2
  suffices a = 0 by rw [ha] at this; linarith
  by_contra hne
  have hz (w : TangentSpace I x) : w = 0 := (smul_eq_zero.mp (key w)).resolve_left hne
  apply hne
  simp only [ha, RicciIntrinsic.act, hz (X x), hz (Y x), hz (mlieBracket I X Y x), map_zero,
    sub_zero]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- On a finite-dimensional source, smoothness of an operator-valued map can be
tested on each fixed vector. -/
theorem contMDiffAt_clm_of_apply {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [FiniteDimensional ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {f : M → F₁ →L[ℝ] F₂} {x : M} {n : ℕ∞ω}
    (h : ∀ v, ContMDiffAt I 𝓘(ℝ, F₂) n (fun y => f y v) x) :
    ContMDiffAt I 𝓘(ℝ, F₁ →L[ℝ] F₂) n f x := by
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt, contDiffWithinAt_clm_apply]
  intro v
  have hv := h v
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt] at hv
  exact hv

/-! ## Smoothness of the Levi-Civita connection, via the Koszul formula -/

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection I M

/-- The Koszul expression for `⟪∇_X Z, W⟫`. It involves only the metric, first
derivatives of scalar functions along fields, and Lie brackets. -/
def koszul (X Z W : ∀ y : M, TangentSpace I y) (y : M) : ℝ :=
  (d% (fun z => inner ℝ (Z z) (W z)) y (X y) + d% (fun z => inner ℝ (W z) (X z)) y (Z y)
    - d% (fun z => inner ℝ (X z) (Z z)) y (W y)
    - inner ℝ (Z y) (mlieBracket I X W y) - inner ℝ (W y) (mlieBracket I Z X y)
    + inner ℝ (X y) (mlieBracket I W Z y)) / 2

theorem koszul_eq {X Z W : ∀ y : M, TangentSpace I y} {y : M}
    (hX : MDiffAt (T% X) y) (hZ : MDiffAt (T% Z) y) (hW : MDiffAt (T% W) y) :
    inner ℝ (cov Z y (X y)) (W y) = koszul I X Z W y :=
  CovariantDerivative.leviCivitaConnection_apply_inner I hX hZ hW

omit [FiniteDimensional ℝ E] in
theorem smooth_inner {A B : ∀ y : M, TangentSpace I y} {x : M}
    (hA : CMDiffAt ∞ (T% A) x) (hB : CMDiffAt ∞ (T% B) x) :
    CMDiffAt ∞ (fun z => inner ℝ (A z) (B z)) x :=
  ContMDiffAt.inner_bundle (IB := I) (F := E) (E := (TangentSpace I : M → Type _))
    (b := fun y : M => y) (v := A) (w := B) hA hB

theorem smooth_koszul {X Z W : ∀ y : M, TangentSpace I y} {x : M}
    (hX : CMDiffAt ∞ (T% X) x) (hZ : CMDiffAt ∞ (T% Z) x) (hW : CMDiffAt ∞ (T% W) x) :
    CMDiffAt ∞ (koszul I X Z W) x := by
  unfold koszul
  exact (((((smooth_act I hX (smooth_inner I hZ hW)).add
    (smooth_act I hZ (smooth_inner I hW hX))).sub (smooth_act I hW (smooth_inner I hX hZ))).sub
    (smooth_inner I hZ (smooth_bracket I hX hW))).sub
    (smooth_inner I hW (smooth_bracket I hZ hX))).add
    (smooth_inner I hX (smooth_bracket I hW hZ)) |>.div_const 2

/-- **The Levi-Civita connection is smooth**: `∇_X Z` is `C^∞` at `x` whenever `X`
and `Z` are. Its metric dual is computed by the Koszul formula on the local
frame of the trivialization at `x`, then the index is raised by the smooth
inverse metric. -/
theorem smoothConnection : RicciIntrinsic.SmoothConnection I (M := M) := by
  intro X Z x hX hZ
  let S := RicciIntrinsic.nabla I X Z
  let α (y : M) := Musical.riesz I y (S y)
  let t := trivializationAt E (TangentSpace I : M → Type _) x
  have hα : ContMDiffAt I (Cotangent.BundleModel I) ∞
      (fun y : M => (⟨y, α y⟩ : Cotangent.BundleSpace I M)) x := by
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    apply contMDiffAt_clm_of_apply
    intro v
    let c : TangentSpace I x := v
    have hc : RicciCoordinates.coord I x c = v := by
      rw [RicciCoordinates.coord, mfderiv_extChartAt_self]; rfl
    have htt : x ∈ t.baseSet := mem_baseSet_trivializationAt' _
    have hv (z : M) (hz : z ∈ t.baseSet) : t.symmL ℝ z v = extend E c z := by
      rw [← hc]
      rw [t.symmL_apply hz, RicciCoordinates.coord,
        ← TangentBundle.continuousLinearMapAt_trivializationAt (I := I) (mem_chart_source H x)]
      change t.symm z (t.continuousLinearMapAt ℝ x c) = t.symm z (t ⟨x, c⟩).2
      rw [t.continuousLinearMapAt_apply_of_mem ℝ htt]
    have hW : CMDiffAt ∞ (T% (extend E c)) x := contMDiffAt_extend I E c
    apply (smooth_koszul I hX hZ hW).congr_of_eventuallyEq
    filter_upwards [t.open_baseSet.mem_nhds htt, nearDiff I hX, nearDiff I hZ, nearDiff I hW]
      with z hz h1 h2 h3
    change (ContinuousLinearMap.inCoordinates E (TangentSpace I : M → Type _) ℝ (Trivial M ℝ)
      x z x z (α z)) v = koszul I X Z (extend E c) z
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
    rw [hv z hz, ← koszul_eq I h1 h2 h3]
    simp [α, Musical.riesz, S, RicciIntrinsic.nabla]
  have hh := (Musical.contMDiff_sharp (n := ∞) (M := M) I).contMDiffAt.comp x hα
  exact hh.congr_of_eventuallyEq <| Eventually.of_forall fun y => by
    change (⟨y, S y⟩ : TangentBundle I M) = ⟨y, (Musical.riesz I y).symm (α y)⟩
    exact congrArg (TotalSpace.mk y) ((Musical.riesz I y).symm_apply_apply (S y)).symm

/-! ## Tensorial curvature and the Ricci section in a fixed frame -/

/-- The tensorial curvature operator of `RicciIntrinsic`, with both of its
analytic hypotheses now proved. -/
def curvature (x : M) : RicciTensor.Operator (TangentSpace I x) :=
  RicciIntrinsic.curvatureOfLaws I (smoothConnection I) (bracketActsOnScalars I) x

/-- On all locally smooth fields, `curvature x (Y x) (Z x) (X x)` is
`∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z` at `x`. -/
theorem represents : RicciTensor.Represents I (curvature I (M := M)) :=
  RicciIntrinsic.represents_of_laws I (smoothConnection I) (bracketActsOnScalars I)

/-- Comparison with the effective Ricci tensor: `metricRicci x` is, unconditionally,
the trace of `w ↦ R(w,u)v` for the tensorial Levi-Civita curvature. -/
theorem metricRicci_eq_trace (x : M) :
    RicciTensor.metricRicci I x = RicciTensor.ricci (curvature I x) :=
  RicciTensor.metricRicci_eq I (represents I) x

theorem smooth_commutator {X Y Z : ∀ y : M, TangentSpace I y} {x : M}
    (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x) (hZ : CMDiffAt ∞ (T% Z) x) :
    CMDiffAt ∞ (T% (RicciTensor.commutator I X Y Z)) x := by
  have sc : RicciIntrinsic.SmoothConnection I (M := M) := smoothConnection I
  have e : RicciTensor.commutator I X Y Z =
      RicciIntrinsic.nabla I X (RicciIntrinsic.nabla I Y Z) -
        RicciIntrinsic.nabla I Y (RicciIntrinsic.nabla I X Z) -
        RicciIntrinsic.nabla I (mlieBracket I X Y) Z := rfl
  rw [e]
  exact ((sc hX (sc hY hZ)).sub_section (sc hY (sc hX hZ))).sub_section
    (sc (smooth_bracket I hX hY) hZ)

/-- At every point `y` of the base set of the trivialization at a *fixed* `x0`,
the Ricci form on two smooth fields is the trace computed in the local frame of
that trivialization. -/
theorem metricRicci_eq_frame_sum {x0 y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I : M → Type _) x0).baseSet)
    {V W : ∀ z : M, TangentSpace I z} (hV : CMDiffAt ∞ (T% V) y) (hW : CMDiffAt ∞ (T% W) y) :
    RicciTensor.metricRicci I y (V y) (W y) =
      ∑ i, (trivializationAt E (TangentSpace I : M → Type _) x0).localFrameCoeff I
        (Module.finBasis ℝ E) i y (RicciTensor.commutator I
          ((trivializationAt E (TangentSpace I : M → Type _) x0).localFrame
            (Module.finBasis ℝ E) i) V W y) := by
  set t := trivializationAt E (TangentSpace I : M → Type _) x0
  set b := Module.finBasis ℝ E
  rw [RicciTensor.metricRicci_eq I (represents I) y]
  let B := t.basisAt b hy
  change LinearMap.trace ℝ _ (curvature I y (V y) (W y)) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag, LinearMap.toMatrix_apply]
  have hB : B i = t.localFrame b i y := (t.localFrame_apply_of_mem_baseSet b hy).symm
  rw [hB, represents I y _ V W (contMDiffAt_localFrame_of_mem ∞ t b i hy) hV hW]
  exact (t.localFrameCoeff_apply_of_mem_baseSet b hy _ i).symm

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The field with constant coordinates `v` in the trivialization at `x0` is smooth
on the whole base set. -/
theorem contMDiffOn_coordField (x0 : M) (v : E) :
    CMDiff[(trivializationAt E (TangentSpace I : M → Type _) x0).baseSet] ∞
      (T% (fun y : M => ((trivializationAt E (TangentSpace I : M → Type _) x0).symm y v :
        TangentSpace I y))) := by
  set t := trivializationAt E (TangentSpace I : M → Type _) x0
  rw [t.contMDiffOn_section_baseSet_iff]
  apply (contMDiffOn_const (c := v)).congr
  intro y hy
  simp [t.apply_mk_symm hy]

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem smooth_coordField (x0 : M) (v : E) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I : M → Type _) x0).baseSet) :
    CMDiffAt ∞ (T% (fun y : M => ((trivializationAt E (TangentSpace I : M → Type _) x0).symm y v :
        TangentSpace I y))) y :=
  (contMDiffOn_coordField I x0 v).contMDiffAt
    ((trivializationAt E (TangentSpace I : M → Type _) x0).open_baseSet.mem_nhds hy)

/-- The frame expression is smooth at `x0`. -/
theorem smooth_frame_sum (x0 : M) {V W : ∀ z : M, TangentSpace I z}
    (hV : CMDiffAt ∞ (T% V) x0) (hW : CMDiffAt ∞ (T% W) x0) :
    CMDiffAt ∞ (fun y => ∑ i, (trivializationAt E (TangentSpace I : M → Type _) x0).localFrameCoeff
      I (Module.finBasis ℝ E) i y (RicciTensor.commutator I
        ((trivializationAt E (TangentSpace I : M → Type _) x0).localFrame
          (Module.finBasis ℝ E) i) V W y)) x0 := by
  have ht : x0 ∈ (trivializationAt E (TangentSpace I : M → Type _) x0).baseSet :=
    mem_baseSet_trivializationAt' _
  have hterm (i : Fin (Module.finrank ℝ E)) : CMDiffAt ∞ (fun y =>
      (trivializationAt E (TangentSpace I : M → Type _) x0).localFrameCoeff
        I (Module.finBasis ℝ E) i y (RicciTensor.commutator I
          ((trivializationAt E (TangentSpace I : M → Type _) x0).localFrame
            (Module.finBasis ℝ E) i) V W y)) x0 := by
    have hc := smooth_commutator I (contMDiffAt_localFrame_of_mem ∞
      (trivializationAt E (TangentSpace I : M → Type _) x0) (Module.finBasis ℝ E) i ht) hV hW
    have h3 := contMDiffAt_localFrameCoeff (Module.finBasis ℝ E) ht hc i
    exact h3
  exact ContMDiffAt.sum fun i _ => hterm i

/-- The coordinates of Ricci in the fixed trivialization at `x0` are smooth at `x0`. -/
theorem smooth_ricci_coords (x0 : M) (v w : E) :
    CMDiffAt ∞ (fun y => RicciTensor.metricRicci I y
      ((trivializationAt E (TangentSpace I : M → Type _) x0).symm y v)
      ((trivializationAt E (TangentSpace I : M → Type _) x0).symm y w)) x0 := by
  have ht : x0 ∈ (trivializationAt E (TangentSpace I : M → Type _) x0).baseSet :=
    mem_baseSet_trivializationAt' _
  have h1 := smooth_frame_sum I x0 (smooth_coordField I x0 v ht) (smooth_coordField I x0 w ht)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I : M → Type _) x0).open_baseSet.mem_nhds ht]
    with y hy
  have h2 := metricRicci_eq_frame_sum I hy (smooth_coordField I x0 v hy)
    (smooth_coordField I x0 w hy)
  exact h2

/-- **Smoothness of the Ricci section.** `metricRicci` is a `C^∞` section of the
bundle of bilinear forms on `TM`. -/
theorem contMDiff_metricRicci : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
      (E := fun x => TangentSpace I x →L[ℝ] Cotangent.Fiber I x)
      (RicciTensor.metricRicci I x).toContinuousBilinearMap) := by
  intro x0
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_apply
  intro v
  apply contMDiffAt_clm_of_apply
  intro w
  set t := trivializationAt E (TangentSpace I : M → Type _) x0
  have ht : x0 ∈ t.baseSet := mem_baseSet_trivializationAt' _
  apply (smooth_ricci_coords I x0 v w).congr_of_eventuallyEq
  filter_upwards [t.open_baseSet.mem_nhds ht] with y hy
  rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _)]
  simp

end Taghavi.RicciSmooth
