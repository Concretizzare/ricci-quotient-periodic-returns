module

public import Taghavi.RoundMetric

/-! # The Ricci tensor of the round product metric on `Sⁿ × Sᵐ`

The preferred chart of Mathlib at `x = (x₁, x₂)` is the product of the stereographic
projections from `-x₁` and `-x₂`. In it the metric is
`confFactor p₁ ⟪a₁, b₁⟫ + confFactor p₂ ⟪a₂, b₂⟫` (`metricComponent_eq`). At the chart center
the first derivatives vanish, and the verified bridge
`RicciCoordinates.coordinateRicci_eq_leviCivitaRicci` gives Mathlib's Levi-Civita Ricci
tensor from the second derivatives:

  `Ric_x(u, w) = (n - 1) ⟪u₁, w₁⟫ + (m - 1) ⟪u₂, w₂⟫` (`metricRicci_eq`).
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

/-! ## The preferred chart -/

section Chart

variable (x : SphereProduct E F)

theorem incl_extChartAt_symm (p : Model n m) :
    incl ((extChartAt I x).symm p) = (param (-x.1) p.1, param (-x.2) p.2) := rfl

theorem range_I : range (I) = univ := ModelWithCorners.Boundaryless.range_eq_univ

theorem mem_target (p : Model n m) : p ∈ (extChartAt I x).target := by
  rw [extChartAt_target, range_I]
  refine ⟨?_, mem_univ _⟩
  change p.1 ∈ (stereographic' n (-x.1)).target ∧ p.2 ∈ (stereographic' m (-x.2)).target
  simp

set_option backward.defeqAttrib.useBackward true in
theorem stereographic'_neg_self {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {k : ℕ}
    [Fact (Module.finrank ℝ G = k + 1)] (v : sphere (0 : G) 1) :
    stereographic' k (-v) v = 0 := by
  dsimp [stereographic']
  simp only [EmbeddingLike.map_eq_zero_iff]
  apply stereographic_neg_apply

theorem extChartAt_self : extChartAt I x x = 0 := by
  change (stereographic' n (-x.1) x.1, stereographic' m (-x.2) x.2) = 0
  rw [stereographic'_neg_self, stereographic'_neg_self]
  rfl

theorem extChartAt_symm_zero : (extChartAt I x).symm 0 = x := by
  rw [← extChartAt_self x]
  exact (extChartAt I x).left_inv (mem_extChartAt_source x)

theorem mem_chart_source_symm (p : Model n m) : (extChartAt I x).symm p ∈
    (chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) x).source := by
  rw [← extChartAt_source I]
  exact (extChartAt I x).map_target (mem_target x p)

/-- **Derivative of the inverse chart, read in the ambient space.** -/
theorem dIncl_mfderivWithin_symm (p a : Model n m) {y : SphereProduct E F}
    (hy : (extChartAt I x).symm p = y) :
    dIncl y (mfderivWithin 𝓘(ℝ, Model n m) I (extChartAt I x).symm (range I) p a) =
      (fderiv ℝ (param (-x.1)) p.1 a.1, fderiv ℝ (param (-x.2)) p.2 a.2) := by
  subst hy
  have hs : MDifferentiableAt 𝓘(ℝ, Model n m) I (extChartAt I x).symm p := by
    have := mdifferentiableWithinAt_extChartAt_symm (mem_target x p)
    rwa [range_I, mdifferentiableWithinAt_univ] at this
  rw [range_I, mfderivWithin_univ]
  have hc := mfderiv_comp p ((contMDiff_incl (n := n) (m := m) _).mdifferentiableAt (by simp)) hs
  have he : (incl ∘ (extChartAt I x).symm) = fun p : Model n m =>
      (param (-x.1) p.1, param (-x.2) p.2) := funext (incl_extChartAt_symm x)
  have hG : HasFDerivAt (fun p : Model n m => (param (-x.1) p.1, param (-x.2) p.2))
      (((fderiv ℝ (param (-x.1)) p.1).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((fderiv ℝ (param (-x.2)) p.2).comp (ContinuousLinearMap.snd ℝ _ _))) p :=
    (((hasFDerivAt_param (-x.1) p.1).differentiableAt.hasFDerivAt.comp p hasFDerivAt_fst).prodMk
      ((hasFDerivAt_param (-x.2) p.2).differentiableAt.hasFDerivAt.comp p hasFDerivAt_snd))
  rw [he, mfderiv_eq_fderiv, hG.fderiv] at hc
  have := congrArg (fun L : Model n m →L[ℝ] E × F => L a) hc
  exact this.symm

theorem coord_apply (a : TangentSpace I x) : RicciCoordinates.coord I x a = a := by
  rw [RicciCoordinates.coord, mfderiv_extChartAt_self]; rfl

/-- **The round metric in the preferred chart is conformally flat on each factor.** -/
theorem metricComponent_eq (a b : Model n m) :
    RicciCoordinates.metricComponent I x a b =
      fun p : Model n m => confFactor p.1 * ⟪a.1, b.1⟫ + confFactor p.2 * ⟪a.2, b.2⟫ := by
  funext p
  set y := (extChartAt I x).symm p with hydef
  have hy : y ∈ (chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))) x).source :=
    mem_chart_source_symm x p
  have hp : extChartAt I x y = p := (extChartAt I x).right_inv (mem_target x p)
  have ha := RicciCoordinates.extend_in_chart I x y hy a
  have hb := RicciCoordinates.extend_in_chart I x y hy b
  rw [hp, coord_apply] at ha hb
  have da := dIncl_mfderivWithin_symm x p a (y := y) hydef.symm
  have db := dIncl_mfderivWithin_symm x p b (y := y) hydef.symm
  change ⟪FiberBundle.extend (Model n m)
      (E := (TangentSpace I : SphereProduct E F → Type _)) (a : TangentSpace I x) y,
    FiberBundle.extend (Model n m)
      (E := (TangentSpace I : SphereProduct E F → Type _)) (b : TangentSpace I x) y⟫ = _
  rw [inner_eq, ha, hb, da, db, prodInner_apply, inner_fderiv_param, inner_fderiv_param]

end Chart

/-! ## Derivatives of the metric coefficients at the chart center -/

section Center

/-- The two factor pairings on the model space. -/
def Q₁ (a b : Model n m) : ℝ := ⟪a.1, b.1⟫
def Q₂ (a b : Model n m) : ℝ := ⟪a.2, b.2⟫

theorem Q₁_comm (a b : Model n m) : Q₁ a b = Q₁ b a := real_inner_comm _ _
theorem Q₂_comm (a b : Model n m) : Q₂ a b = Q₂ b a := real_inner_comm _ _

/-- The metric coefficient as an explicit function on the model space. -/
def coeff (a b : Model n m) (p : Model n m) : ℝ :=
  confFactor p.1 * Q₁ a b + confFactor p.2 * Q₂ a b

/-- Its derivative. -/
def coeffDeriv (a b : Model n m) (p : Model n m) : Model n m →L[ℝ] ℝ :=
  Q₁ a b • (confDeriv p.1).comp (ContinuousLinearMap.fst ℝ _ _) +
    Q₂ a b • (confDeriv p.2).comp (ContinuousLinearMap.snd ℝ _ _)

theorem hasFDerivAt_coeff (a b p : Model n m) :
    HasFDerivAt (coeff a b) (coeffDeriv a b p) p := by
  have h1 := ((hasFDerivAt_confFactor p.1).comp p hasFDerivAt_fst).mul_const (Q₁ a b)
  have h2 := ((hasFDerivAt_confFactor p.2).comp p hasFDerivAt_snd).mul_const (Q₂ a b)
  exact h1.add h2

theorem fderiv_coeff (a b : Model n m) : fderiv ℝ (coeff a b) = coeffDeriv a b :=
  funext fun p => (hasFDerivAt_coeff a b p).fderiv

theorem hasFDerivAt_coeffDeriv_zero (a b : Model n m) :
    ∃ D : Model n m →L[ℝ] Model n m →L[ℝ] ℝ, HasFDerivAt (coeffDeriv a b) D 0 ∧
      ∀ u v, D u v = -(Q₁ u v * Q₁ a b) - Q₂ u v * Q₂ a b := by
  have h1 : HasFDerivAt (fun p : Model n m => confDeriv p.1)
      ((-(innerSL ℝ : _ →L[ℝ] _ →L[ℝ] ℝ)).comp (ContinuousLinearMap.fst ℝ _ _)) 0 := by
    have h0 : HasFDerivAt (confDeriv (G := EuclideanSpace ℝ (Fin n))) (-(innerSL ℝ))
        ((0 : Model n m).1) := hasFDerivAt_confDeriv_zero
    exact h0.comp (0 : Model n m) (hasFDerivAt_fst (p := (0 : Model n m)))
  have h2 : HasFDerivAt (fun p : Model n m => confDeriv p.2)
      ((-(innerSL ℝ : _ →L[ℝ] _ →L[ℝ] ℝ)).comp (ContinuousLinearMap.snd ℝ _ _)) 0 := by
    have h0 : HasFDerivAt (confDeriv (G := EuclideanSpace ℝ (Fin m))) (-(innerSL ℝ))
        ((0 : Model n m).2) := hasFDerivAt_confDeriv_zero
    exact h0.comp (0 : Model n m) (hasFDerivAt_snd (p := (0 : Model n m)))
  have k1 := (h1.clm_comp (hasFDerivAt_const (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin m))) 0)).const_smul (Q₁ a b)
  have k2 := (h2.clm_comp (hasFDerivAt_const (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin m))) 0)).const_smul (Q₂ a b)
  refine ⟨_, (k1.add k2).congr_of_eventuallyEq (Eventually.of_forall fun p => rfl), ?_⟩
  · intro u v
    simp only [ContinuousLinearMap.add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, neg_apply, innerSL_apply_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Q₁, Q₂, map_zero]
    ring

variable (x : SphereProduct E F)

theorem metricComponent_eq_coeff (a b : Model n m) :
    RicciCoordinates.metricComponent I x a b = coeff a b :=
  metricComponent_eq x a b

/-- First derivatives of the metric vanish at the chart center. -/
theorem first_eq_zero (u a b : TangentSpace I x) : RicciCoordinates.first I x u a b = 0 := by
  rw [RicciCoordinates.first, metricComponent_eq_coeff, range_I, fderivWithin_univ, fderiv_coeff,
    extChartAt_self]
  simp [coeffDeriv]

/-- Second derivatives of the metric at the chart center. -/
theorem second_eq (u v a b : TangentSpace I x) :
    RicciCoordinates.second I x u v a b = -(Q₁ u v * Q₁ a b) - Q₂ u v * Q₂ a b := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_coeffDeriv_zero a b
  rw [RicciCoordinates.second, metricComponent_eq_coeff, range_I, fderivWithin_univ,
    fderivWithin_univ, fderiv_coeff, extChartAt_self, hD.fderiv, coord_apply, coord_apply]
  exact hDv u v

theorem christoffel_eq_zero (a b c : TangentSpace I x) :
    RicciCoordinates.christoffel I x a b c = 0 := by
  simp [RicciCoordinates.christoffel, first_eq_zero]

/-- **The lowered curvature at the chart center**: a product of two round spheres. -/
theorem lowerCurvature_eq (a b c d : TangentSpace I x) :
    RicciCoordinates.lowerCurvature I x a b c d =
      Q₁ a d * Q₁ b c - Q₁ a c * Q₁ b d + (Q₂ a d * Q₂ b c - Q₂ a c * Q₂ b d) := by
  simp only [RicciCoordinates.lowerCurvature, christoffel_eq_zero, mul_zero, sub_zero,
    Finset.sum_const_zero, add_zero, second_eq]
  rw [Q₁_comm b c, Q₁_comm b d, Q₂_comm b c, Q₂_comm b d, Q₁_comm d b, Q₂_comm d b]
  ring

end Center

/-! ## The Ricci tensor -/

section Ricci

variable (x : SphereProduct E F)

/-- At the chart center the Riemannian inner product is the model one. -/
theorem inner_center (a b : TangentSpace I x) : ⟪a, b⟫ = Q₁ a b + Q₂ a b := by
  have h := congrFun (metricComponent_eq_coeff x a b) (extChartAt I x x)
  rw [extChartAt_self] at h
  change ⟪FiberBundle.extend (Model n m) (E := (TangentSpace I : SphereProduct E F → Type _))
      (a : TangentSpace I x) ((extChartAt I x).symm 0),
    FiberBundle.extend (Model n m) (E := (TangentSpace I : SphereProduct E F → Type _))
      (b : TangentSpace I x) ((extChartAt I x).symm 0)⟫ = _ at h
  rw [extChartAt_symm_zero, FiberBundle.extend_apply_self, FiberBundle.extend_apply_self] at h
  rw [h]
  simp [coeff]

/-- Projections on the two factors of the model space. -/
def proj₁ : Model n m →ₗ[ℝ] Model n m := LinearMap.prodMap LinearMap.id 0
def proj₂ : Model n m →ₗ[ℝ] Model n m := LinearMap.prodMap 0 LinearMap.id

/-- The projections, as endomorphisms of the tangent space at `x`. -/
def tproj₁ : TangentSpace I x →ₗ[ℝ] TangentSpace I x := proj₁
def tproj₂ : TangentSpace I x →ₗ[ℝ] TangentSpace I x := proj₂

theorem inner_proj₁ (a b : TangentSpace I x) : ⟪tproj₁ x a, b⟫ = Q₁ a b := by
  rw [inner_center]
  change ⟪a.1, b.1⟫ + ⟪(0 : EuclideanSpace ℝ (Fin m)), b.2⟫ = ⟪a.1, b.1⟫
  rw [inner_zero_left, add_zero]

theorem inner_proj₂ (a b : TangentSpace I x) : ⟪tproj₂ x a, b⟫ = Q₂ a b := by
  rw [inner_center]
  change ⟪(0 : EuclideanSpace ℝ (Fin n)), b.1⟫ + ⟪a.2, b.2⟫ = ⟪a.2, b.2⟫
  rw [inner_zero_left, zero_add]

theorem sum_Q₁ {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (b c : TangentSpace I x) : ∑ i, Q₁ (e i) c * Q₁ b (e i) = Q₁ b c := by
  calc ∑ i, Q₁ (e i) c * Q₁ b (e i) =
        ∑ i, ⟪tproj₁ x c, e i⟫ * ⟪e i, tproj₁ x b⟫ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [inner_proj₁, real_inner_comm, inner_proj₁, Q₁_comm (e i) c]
    _ = ⟪tproj₁ x c, tproj₁ x b⟫ := e.sum_inner_mul_inner _ _
    _ = Q₁ b c := by
      rw [inner_proj₁]; change ⟪c.1, b.1⟫ = ⟪b.1, c.1⟫; exact real_inner_comm _ _

theorem sum_Q₂ {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (b c : TangentSpace I x) : ∑ i, Q₂ (e i) c * Q₂ b (e i) = Q₂ b c := by
  calc ∑ i, Q₂ (e i) c * Q₂ b (e i) =
        ∑ i, ⟪tproj₂ x c, e i⟫ * ⟪e i, tproj₂ x b⟫ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [inner_proj₂, real_inner_comm, inner_proj₂, Q₂_comm (e i) c]
    _ = ⟪tproj₂ x c, tproj₂ x b⟫ := e.sum_inner_mul_inner _ _
    _ = Q₂ b c := by
      rw [inner_proj₂]; change ⟪c.2, b.2⟫ = ⟪b.2, c.2⟫; exact real_inner_comm _ _

theorem trace_Q₁ {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, Q₁ (e i) (e i) = n := by
  have h := LinearMap.trace_eq_sum_inner (tproj₁ x) e
  have ht : LinearMap.trace ℝ (TangentSpace I x) (tproj₁ x) = n := by
    change LinearMap.trace ℝ (Model n m) proj₁ = n
    simp [proj₁, LinearMap.trace_prodMap', LinearMap.trace_id]
  rw [ht] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm, inner_proj₁]

theorem trace_Q₂ {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, Q₂ (e i) (e i) = m := by
  have h := LinearMap.trace_eq_sum_inner (tproj₂ x) e
  have ht : LinearMap.trace ℝ (TangentSpace I x) (tproj₂ x) = m := by
    change LinearMap.trace ℝ (Model n m) proj₂ = m
    simp [proj₂, LinearMap.trace_prodMap', LinearMap.trace_id]
  rw [ht] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm, inner_proj₂]

theorem sum_lowerCurvature {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (b c : TangentSpace I x) :
    ∑ i, RicciCoordinates.lowerCurvature I x (e i) b c (e i) =
      ((n : ℝ) - 1) * Q₁ b c + ((m : ℝ) - 1) * Q₂ b c := by
  simp only [lowerCurvature_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [trace_Q₁ x e, trace_Q₂ x e, sum_Q₁ x e b c, sum_Q₂ x e b c]
  ring

/-- The bilinear form `(n - 1) ⟪·₁, ·₁⟫ + (m - 1) ⟪·₂, ·₂⟫` on the model space. -/
def roundRicciForm : LinearMap.BilinForm ℝ (Model n m) :=
  ((n : ℝ) - 1) • (innerₗ (EuclideanSpace ℝ (Fin n))).compl₁₂ (LinearMap.fst ℝ _ _)
      (LinearMap.fst ℝ _ _) +
    ((m : ℝ) - 1) • (innerₗ (EuclideanSpace ℝ (Fin m))).compl₁₂ (LinearMap.snd ℝ _ _)
      (LinearMap.snd ℝ _ _)

theorem roundRicciForm_apply (u w : Model n m) :
    roundRicciForm u w = ((n : ℝ) - 1) * Q₁ u w + ((m : ℝ) - 1) * Q₂ u w := by
  simp [roundRicciForm, Q₁, Q₂]

/-- The same form on the tangent space at `x`. -/
def tRoundRicci : LinearMap.BilinForm ℝ (TangentSpace I x) := roundRicciForm

theorem tRoundRicci_apply (u w : TangentSpace I x) :
    tRoundRicci x u w = ((n : ℝ) - 1) * Q₁ u w + ((m : ℝ) - 1) * Q₂ u w :=
  roundRicciForm_apply u w

theorem coordinateRicci_eq : RicciCoordinates.coordinateRicci I x = tRoundRicci x := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  apply e.toBasis.ext
  intro j
  apply e.toBasis.ext
  intro k
  rw [tRoundRicci_apply]
  dsimp only [e]
  simp only [RicciCoordinates.coordinateRicci, Module.Basis.constr_basis]
  exact sum_lowerCurvature x _ _ _

/-- **The Levi-Civita Ricci tensor of the round product metric** (Mathlib's connection,
computed by `RicciTensor.metricRicci`), in the coordinates of Mathlib's chart at `x`:
`Ric_x(u, w) = (n - 1) ⟪u₁, w₁⟫ + (m - 1) ⟪u₂, w₂⟫`. -/
theorem metricRicci_eq (u w : TangentSpace I x) :
    RicciTensor.metricRicci I x u w = ((n : ℝ) - 1) * Q₁ u w + ((m : ℝ) - 1) * Q₂ u w := by
  rw [← RicciCoordinates.coordinateRicci_eq_leviCivitaRicci, coordinateRicci_eq,
    tRoundRicci_apply]

end Ricci

end Taghavi.RoundMetric
