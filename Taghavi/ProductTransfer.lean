module

public import Taghavi.ProductLift

/-! # Transfer of the Hamiltonian field and of compact confinement

For any function `H` on `T*(Sⁿ × Sᵐ)` that agrees off the zero section with the
ambient quotient `A/(A+B)` composed with `productLift`:

* `mfderiv_productLift_hamField`: `productLift` maps the canonical Hamiltonian field
  `hamField H` (built in `SymplecticChart` from `H` alone) to the ambient field
  `CompactProduct.hamiltonianField`;
* `confinement_of_comparison`: every integral curve of `hamField H` in the punctured
  cotangent bundle, on any open time interval, stays in one compact subset of the
  punctured bundle that depends only on the initial point.

The comparison `H = A/(A+B) ∘ productLift` for the Ricci quotient of the round product
metric is an explicit hypothesis here: Mathlib has no Riemannian metric on spheres.
-/

@[expose] public section
noncomputable section
namespace Taghavi.ProductTransfer
open Bundle Set Filter Function Cotangent Metric TopologicalSpace ProductLift
open scoped Manifold Bundle Topology ContDiff InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {n m : ℕ} [Fact (Module.finrank ℝ E = n + 1)] [Fact (Module.finrank ℝ F = m + 1)]
  (o₁ : sphere (0 : E) 1) (o₂ : sphere (0 : F) 1)

/-- The model vector space of the product. -/
abbrev Model (n m : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)

/-- The ambient phase space of `CompactProduct`. -/
abbrev Amb (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F] := (E × E) × (F × F)

/-! ## Speeds and the zero section -/

theorem productLift_eq_zero_of {z : ProductCotangent E F n m} (hz : z.2 = 0) :
    (productLift o₁ o₂ z).1.2 = 0 ∧ (productLift o₁ o₂ z).2.2 = 0 := by
  have hα : momentum o₁ o₂ z = 0 := by
    simp only [momentum, PhaseLift.pullCovector, hz]
    rfl
  simp [productLift, hα, projOrth]

theorem ne_zero_of_totalSpeed_pos {z : ProductCotangent E F n m}
    (h : 0 < CompactProduct.totalSpeed (productLift o₁ o₂ z)) : z.2 ≠ 0 := by
  intro hz
  obtain ⟨h₁, h₂⟩ := productLift_eq_zero_of o₁ o₂ hz
  simp [CompactProduct.totalSpeed, CompactProduct.squaredSpeed, h₁, h₂] at h

theorem totalSpeed_pos {z : ProductCotangent E F n m} (hz : z.2 ≠ 0) :
    0 < CompactProduct.totalSpeed (productLift o₁ o₂ z) := by
  by_contra h
  have h0 : CompactProduct.totalSpeed (productLift o₁ o₂ z) = 0 :=
    le_antisymm (not_lt.mp h) (by unfold CompactProduct.totalSpeed CompactProduct.squaredSpeed; positivity)
  have h₁ : (productLift o₁ o₂ z).1.2 = 0 := by
    unfold CompactProduct.totalSpeed CompactProduct.squaredSpeed at h0
    have : ‖(productLift o₁ o₂ z).1.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(productLift o₁ o₂ z).2.2‖, sq_nonneg ‖(productLift o₁ o₂ z).1.2‖]
    simpa using this
  have h₂ : (productLift o₁ o₂ z).2.2 = 0 := by
    unfold CompactProduct.totalSpeed CompactProduct.squaredSpeed at h0
    have : ‖(productLift o₁ o₂ z).2.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(productLift o₁ o₂ z).2.2‖, sq_nonneg ‖(productLift o₁ o₂ z).1.2‖]
    simpa using this
  apply hz
  rw [← pairing_productLift_comp o₁ o₂ z]
  apply ContinuousLinearMap.ext
  intro u
  simp [h₁, h₂]

theorem productLift_mem_nonzeroPhase {z : ProductCotangent E F n m} (hz : z.2 ≠ 0) :
    productLift o₁ o₂ z ∈ CompactProduct.nonzeroPhase E F :=
  ⟨(productLift_mem o₁ o₂ z).1, (productLift_mem o₁ o₂ z).2, totalSpeed_pos o₁ o₂ hz⟩

/-! ## The derivative in the chart centred at a point -/

/-- The derivative of `productLift` read in the chart centred at `z`. -/
def chartDeriv (z : ProductCotangent E F n m) : Phase (Model n m) →L[ℝ] Amb E F :=
  fderiv ℝ (productLift o₁ o₂ ∘ (extChartAt (BundleModel (ProdModel n m)) z).symm)
    (extChartAt (BundleModel (ProdModel n m)) z z)

theorem mem_target (z : ProductCotangent E F n m) :
    extChartAt (BundleModel (ProdModel n m)) z z ∈ (extChartAt (BundleModel (ProdModel n m)) z).target :=
  mem_extChartAt_target z

set_option backward.isDefEq.respectTransparency false in
theorem mfderiv_productLift (z : ProductCotangent E F n m) :
    mfderiv (BundleModel (ProdModel n m)) 𝓘(ℝ, Amb E F) (productLift o₁ o₂) z = chartDeriv o₁ o₂ z := by
  have hd : MDifferentiableAt (BundleModel (ProdModel n m)) 𝓘(ℝ, Amb E F) (productLift o₁ o₂) z :=
    (contMDiff_productLift o₁ o₂ z).mdifferentiableAt (by simp)
  have hw : writtenInExtChartAt (BundleModel (ProdModel n m)) 𝓘(ℝ, Amb E F) z (productLift o₁ o₂) =
      productLift o₁ o₂ ∘ (extChartAt (BundleModel (ProdModel n m)) z).symm := by
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp]
  rw [hd.mfderiv_abuse, hw, (BundleModel (ProdModel n m)).range_eq_univ, fderivWithin_univ]
  rfl

theorem omega_chartDeriv (z : ProductCotangent E F n m) (u w : Phase (Model n m)) :
    CompactProduct.ambientOmega (chartDeriv o₁ o₂ z u).1 (chartDeriv o₁ o₂ z w).1 +
      CompactProduct.ambientOmega (chartDeriv o₁ o₂ z u).2 (chartDeriv o₁ o₂ z w).2 =
      omega u w :=
  omega_productLift_chart o₁ o₂ z (mem_target z) u w

theorem chartDeriv_injective (z : ProductCotangent E F n m) :
    Function.Injective (chartDeriv o₁ o₂ z) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  apply omega_injective'
  apply ContinuousLinearMap.ext
  intro w
  have h := omega_chartDeriv o₁ o₂ z u w
  rw [hu] at h
  simp only [CompactProduct.ambientOmega, Prod.fst_zero, Prod.snd_zero, omega_apply, map_zero,
    ContinuousLinearMap.zero_apply, sub_zero, zero_sub, add_zero] at h
  rw [omega_zero, zero_apply, omega_apply]
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- **Tangency.** The derivative takes values in the linearized constraints. -/
theorem chartDeriv_tangent (z : ProductCotangent E F n m) (u : Phase (Model n m)) :
    CompactProduct.TangentAt (productLift o₁ o₂ z).1 (chartDeriv o₁ o₂ z u).1 ∧
      CompactProduct.TangentAt (productLift o₁ o₂ z).2 (chartDeriv o₁ o₂ z u).2 := by
  set c := extChartAt (BundleModel (ProdModel n m)) z
  have hx := mem_target (n := n) (m := m) (E := E) (F := F) z
  have hd : DifferentiableAt ℝ (productLift o₁ o₂ ∘ c.symm) (c z) :=
    (contMDiffAt_iff_contDiffAt.mp ((contMDiff_productLift o₁ o₂ _).comp _
      (SymplecticChart.contMDiffAt_chart_symm (ProdModel n m) z hx))).differentiableAt (by simp)
  have hz : (productLift o₁ o₂ ∘ c.symm) (c z) = productLift o₁ o₂ z := by
    simp only [Function.comp_apply]
    rw [c.left_inv (mem_extChartAt_source z)]
  have ev : ∀ᶠ y in 𝓝 (c z), CompactProduct.sphereConstraint ((productLift o₁ o₂ ∘ c.symm) y).1 = 0 ∧
      CompactProduct.sphereConstraint ((productLift o₁ o₂ ∘ c.symm) y).2 = 0 :=
    Eventually.of_forall fun y =>
      ⟨(CompactProduct.sphereConstraint_zero_iff _).mpr (productLift_mem o₁ o₂ _).1,
        (CompactProduct.sphereConstraint_zero_iff _).mpr (productLift_mem o₁ o₂ _).2⟩
  have h₁ := (CompactProduct.hasFDerivAt_sphereConstraint _).comp (c z)
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := (productLift o₁ o₂ ∘ c.symm) (c z))).comp (c z)
      hd.hasFDerivAt)
  have h₂ := (CompactProduct.hasFDerivAt_sphereConstraint _).comp (c z)
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := (productLift o₁ o₂ ∘ c.symm) (c z))).comp (c z)
      hd.hasFDerivAt)
  have z₁ := h₁.unique ((hasFDerivAt_const (0 : ℝ × ℝ) (c z)).congr_of_eventuallyEq
    (ev.mono fun y hy => hy.1))
  have z₂ := h₂.unique ((hasFDerivAt_const (0 : ℝ × ℝ) (c z)).congr_of_eventuallyEq
    (ev.mono fun y hy => hy.2))
  have a₁ := congrArg (fun L : Phase (Model n m) →L[ℝ] ℝ × ℝ => L u) z₁
  have a₂ := congrArg (fun L : Phase (Model n m) →L[ℝ] ℝ × ℝ => L u) z₂
  have hzz : c.symm (c z) = z := c.left_inv (mem_extChartAt_source z)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', zero_apply, Function.comp_apply] at a₁ a₂
  rw [hzz] at a₁ a₂
  exact ⟨(CompactProduct.sphereConstraintDeriv_zero_iff _ _).mp a₁,
    (CompactProduct.sphereConstraintDeriv_zero_iff _ _).mp a₂⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem finrank_phase (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    Module.finrank ℝ (Phase X) = 2 * Module.finrank ℝ X := by
  rw [Module.finrank_prod, ← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := X) (F' := ℝ)).finrank_eq,
    Subspace.dual_finrank_eq]
  ring

/-- The linearized constraints at an ambient point. -/
def constraintDeriv (w : Amb E F) : Amb E F →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
  (CompactProduct.sphereConstraintDeriv w.1).prodMap (CompactProduct.sphereConstraintDeriv w.2)

/-- **Surjectivity onto the constrained tangent space**, by injectivity and a dimension count:
both spaces have dimension `2(n+m)`. -/
theorem chartDeriv_surjective (z : ProductCotangent E F n m) {w : Amb E F}
    (hw₁ : CompactProduct.TangentAt (productLift o₁ o₂ z).1 w.1)
    (hw₂ : CompactProduct.TangentAt (productLift o₁ o₂ z).2 w.2) :
    ∃ u, chartDeriv o₁ o₂ z u = w := by
  set L := (constraintDeriv (productLift o₁ o₂ z)).toLinearMap with hL
  set D := (chartDeriv o₁ o₂ z).toLinearMap with hD
  have hsurj : Function.Surjective L := by
    obtain ⟨h₁, h₂⟩ := productLift_mem o₁ o₂ z
    intro y
    obtain ⟨a, ha⟩ := CompactProduct.surjective_sphereConstraintDeriv h₁ y.1
    obtain ⟨b, hb⟩ := CompactProduct.surjective_sphereConstraintDeriv h₂ y.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  have hrange : LinearMap.range D ≤ LinearMap.ker L := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨t₁, t₂⟩ := chartDeriv_tangent o₁ o₂ z u
    rw [LinearMap.mem_ker]
    exact Prod.ext ((CompactProduct.sphereConstraintDeriv_zero_iff _ _).mpr t₁)
      ((CompactProduct.sphereConstraintDeriv_zero_iff _ _).mpr t₂)
  have hE : Module.finrank ℝ E = n + 1 := Fact.out
  have hF : Module.finrank ℝ F = m + 1 := Fact.out
  have hdimD : Module.finrank ℝ (LinearMap.range D) = 2 * (n + m) := by
    rw [LinearMap.finrank_range_of_inj (chartDeriv_injective o₁ o₂ z), finrank_phase,
      Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hdimK : Module.finrank ℝ (LinearMap.ker L) = 2 * (n + m) := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h
    simp only [Module.finrank_prod, Module.finrank_self, hE, hF] at h
    omega
  have heq := Submodule.eq_of_le_of_finrank_eq hrange (hdimD.trans hdimK.symm)
  have hw : w ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker]
    exact Prod.ext ((CompactProduct.sphereConstraintDeriv_zero_iff _ _).mpr hw₁)
      ((CompactProduct.sphereConstraintDeriv_zero_iff _ _).mpr hw₂)
  rw [← heq] at hw
  obtain ⟨u, hu⟩ := hw
  exact ⟨u, hu⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem differentiableAt_hamiltonian {w : Amb E F} (hw : 0 < CompactProduct.totalSpeed w) :
    DifferentiableAt ℝ (CompactProduct.hamiltonian (E := E) (F := F)) w := by
  have hA : ContDiff ℝ 1 (fun z : Amb E F => ‖z.1.2‖ ^ 2) := (contDiff_snd.comp contDiff_fst).norm_sq ℝ
  have hB : ContDiff ℝ 1 (fun z : Amb E F => ‖z.2.2‖ ^ 2) := (contDiff_snd.comp contDiff_snd).norm_sq ℝ
  have h := (hA.contDiffAt (x := w)).div (hA.add hB).contDiffAt hw.ne'
  exact h.differentiableAt one_ne_zero

set_option backward.isDefEq.respectTransparency false in
/-- **The identification carries the canonical Hamiltonian field to the ambient field**,
for every `H` that agrees off the zero section with `A/(A+B) ∘ productLift`. -/
theorem mfderiv_productLift_hamField {H : ProductCotangent E F n m → ℝ}
    (hH : ∀ z : ProductCotangent E F n m, z.2 ≠ 0 →
      H z = CompactProduct.hamiltonian (productLift o₁ o₂ z))
    {z : ProductCotangent E F n m} (hz : z.2 ≠ 0) :
    mfderiv (BundleModel (ProdModel n m)) 𝓘(ℝ, Amb E F) (productLift o₁ o₂) z
        (SymplecticChart.hamField (ProdModel n m) H z) =
      CompactProduct.hamiltonianField (productLift o₁ o₂ z) := by
  rw [mfderiv_productLift]
  set c := extChartAt (BundleModel (ProdModel n m)) z with hc
  set V := SymplecticChart.hamField (ProdModel n m) H z with hVdef
  have hV : omega V = fderiv ℝ (H ∘ c.symm) (c z) := omega_omegaEquiv_symm _
  have hzz : c.symm (c z) = z := c.left_inv (mem_extChartAt_source z)
  have hmem : ∀ᶠ y in 𝓝 (c z), (c.symm y).2 ≠ 0 :=
    (continuousAt_extChartAt_symm z).preimage_mem_nhds
      ((FieldRigidity.isOpen_punctured (ProdModel n m)).mem_nhds (by
        change (c.symm (c z)).2 ≠ 0
        rw [hzz]; exact hz))
  have ev : H ∘ c.symm =ᶠ[𝓝 (c z)] CompactProduct.hamiltonian ∘ (productLift o₁ o₂ ∘ c.symm) := by
    filter_upwards [hmem] with y hy
    exact hH _ hy
  have hx := mem_target (n := n) (m := m) (E := E) (F := F) z
  have hd : DifferentiableAt ℝ (productLift o₁ o₂ ∘ c.symm) (c z) :=
    (contMDiffAt_iff_contDiffAt.mp ((contMDiff_productLift o₁ o₂ _).comp _
      (SymplecticChart.contMDiffAt_chart_symm (ProdModel n m) z hx))).differentiableAt (by simp)
  have hval : (productLift o₁ o₂ ∘ c.symm) (c z) = productLift o₁ o₂ z := by
    simp only [Function.comp_apply]; rw [hzz]
  have hdh : DifferentiableAt ℝ CompactProduct.hamiltonian ((productLift o₁ o₂ ∘ c.symm) (c z)) := by
    rw [hval]; exact differentiableAt_hamiltonian (totalSpeed_pos o₁ o₂ hz)
  have hchain : fderiv ℝ (H ∘ c.symm) (c z) =
      (fderiv ℝ CompactProduct.hamiltonian (productLift o₁ o₂ z)).comp (chartDeriv o₁ o₂ z) := by
    rw [ev.fderiv_eq, fderiv_comp _ hdh hd, hval]
    rfl
  obtain ⟨t₁, t₂⟩ := chartDeriv_tangent o₁ o₂ z V
  apply CompactProduct.hamiltonianField_unique (productLift_mem_nonzeroPhase o₁ o₂ hz) t₁ t₂
  intro w hw₁ hw₂
  obtain ⟨u, rfl⟩ := chartDeriv_surjective o₁ o₂ z hw₁ hw₂
  rw [omega_chartDeriv]
  have h := congrArg (fun L : Phase (Model n m) →L[ℝ] ℝ => L u) (hV.trans hchain)
  exact h.symm

/-- The punctured cotangent bundle of the product. -/
abbrev Punctured (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (n m : ℕ) [Fact (Module.finrank ℝ E = n + 1)] [Fact (Module.finrank ℝ F = m + 1)] :=
  FieldRigidity.punctured (ProdModel n m) (M := SphereProduct E F)

/-- The canonical Hamiltonian field of `H` on the punctured bundle (the same field as in
`SymplecticChart` and `FieldRigidity.Returns`). -/
def canonicalField (H : ProductCotangent E F n m → ℝ) (z : Punctured E F n m) :
    TangentSpace (BundleModel (ProdModel n m)) z :=
  SymplecticChart.hamField (ProdModel n m) H (z : ProductCotangent E F n m)

/-- Integral curves of the canonical field are mapped to solutions of the ambient system. -/
theorem hasDerivAt_productLift_curve {H : ProductCotangent E F n m → ℝ}
    (hH : ∀ z : ProductCotangent E F n m, z.2 ≠ 0 →
      H z = CompactProduct.hamiltonian (productLift o₁ o₂ z))
    {γ : ℝ → Punctured E F n m} {t : ℝ}
    (hγ : IsMIntegralCurveAt γ (canonicalField H) t) :
    HasDerivAt (fun s => productLift o₁ o₂ (γ s : ProductCotangent E F n m))
      (CompactProduct.hamiltonianField (productLift o₁ o₂ (γ t : ProductCotangent E F n m))) t := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (BundleModel (ProdModel n m)) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (canonicalField H (γ t))) := hγ.self_of_nhds
  have hd : MDifferentiableAt (BundleModel (ProdModel n m)) 𝓘(ℝ, Amb E F) (productLift o₁ o₂)
      (γ t : ProductCotangent E F n m) :=
    (contMDiff_productLift o₁ o₂ _).mdifferentiableAt (by simp)
  have hΨ := FieldRigidity.hasMFDerivAt_comp_val
    (U := FieldRigidity.punctured (ProdModel n m) (M := SphereProduct E F)) (z := γ t)
    hd.hasMFDerivAt
  have h2 := hΨ.comp t h1
  rw [hasDerivAt_iff_hasFDerivAt]
  refine (hasMFDerivAt_iff_hasFDerivAt.mp h2).congr_fderiv ?_
  apply ContinuousLinearMap.ext_ring
  have hk := mfderiv_productLift_hamField o₁ o₂ hH (γ t).2
  change mfderiv (BundleModel (ProdModel n m)) 𝓘(ℝ, Amb E F) (productLift o₁ o₂)
      (γ t : ProductCotangent E F n m) ((1 : ℝ →L[ℝ] ℝ) 1 • canonicalField H (γ t)) =
    (1 : ℝ) • CompactProduct.hamiltonianField (productLift o₁ o₂ (γ t : ProductCotangent E F n m))
  have hs := (mfderiv (BundleModel (ProdModel n m)) 𝓘(ℝ, Amb E F) (productLift o₁ o₂)
    (γ t : ProductCotangent E F n m)).map_smul ((1 : ℝ →L[ℝ] ℝ) 1)
      (SymplecticChart.hamField (ProdModel n m) H (γ t : ProductCotangent E F n m))
  exact hs.trans (by rw [hk]; rfl)

/-- **Compact confinement, conditional on the comparison of Hamiltonians.** If `H` agrees off
the zero section with `A/(A+B) ∘ productLift`, then for every initial point `y` of the
punctured cotangent bundle there is a compact subset `K` of the punctured bundle that
contains every integral curve of the canonical Hamiltonian field of `H` through `y`,
on every open time interval. -/
theorem confinement_of_comparison {H : ProductCotangent E F n m → ℝ}
    (hH : ∀ z : ProductCotangent E F n m, z.2 ≠ 0 →
      H z = CompactProduct.hamiltonian (productLift o₁ o₂ z))
    (y : Punctured E F n m) :
    ∃ K : Set (ProductCotangent E F n m), IsCompact K ∧
      K ⊆ (Punctured E F n m : Set (ProductCotangent E F n m)) ∧
      (y : ProductCotangent E F n m) ∈ K ∧
      ∀ (γ : ℝ → Punctured E F n m) (J : Set ℝ), IsOpen J → IsPreconnected J → (0 : ℝ) ∈ J →
        γ 0 = y →
        (∀ t ∈ J, IsMIntegralCurveAt γ (canonicalField H) t) →
        ∀ t ∈ J, (γ t : ProductCotangent E F n m) ∈ K := by
  refine ⟨productLift o₁ o₂ ⁻¹' CompactProduct.speedLevel
      (CompactProduct.totalSpeed (productLift o₁ o₂ (y : ProductCotangent E F n m))),
    ?_, ?_, ?_, ?_⟩
  · exact isCompact_preimage_productLift o₁ o₂ (CompactProduct.isCompact_speedLevel _)
      (fun w hw => ⟨hw.1.1, hw.1.2⟩)
  · intro z hz
    have hpos := totalSpeed_pos o₁ o₂ (z := (y : ProductCotangent E F n m)) y.2
    rw [← hz.2] at hpos
    exact ne_zero_of_totalSpeed_pos o₁ o₂ hpos
  · exact ⟨Set.mem_prod.mpr (productLift_mem o₁ o₂ (y : ProductCotangent E F n m)), rfl⟩
  · intro γ J hJ hconn h0 hγ0 hγ t ht
    have h := CompactProduct.integralCurve_mem_speedLevel
      (curve := fun s => productLift o₁ o₂ (γ s : ProductCotangent E F n m)) hJ hconn
      (fun s _ => productLift_mem_nonzeroPhase o₁ o₂ (γ s).2)
      (fun s hs => hasDerivAt_productLift_curve o₁ o₂ hH (hγ s hs)) h0 ht
    rw [hγ0] at h
    exact h

section SphereCircle

local instance factThree : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩
local instance factTwo : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨by simp⟩

/-- **The case `S² × S¹`** (`S² ⊆ ℝ³`, `S¹ ⊆ ℝ²`), on the connected compact product manifold
of Mathlib, conditional on the comparison `H = A/(A+B) ∘ productLift`. -/
theorem sphereCircle_confinement_of_comparison
    (o₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (o₂ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {H : ProductCotangent (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1 → ℝ}
    (hH : ∀ z : ProductCotangent (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1,
      z.2 ≠ 0 → H z = CompactProduct.hamiltonian (productLift o₁ o₂ z))
    (y : Punctured (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1) :
    ∃ K : Set (ProductCotangent (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1),
      IsCompact K ∧
      K ⊆ (Punctured (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1 :
        Set (ProductCotangent (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1)) ∧
      (y : ProductCotangent (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1) ∈ K ∧
      ∀ (γ : ℝ → Punctured (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1)
        (J : Set ℝ), IsOpen J → IsPreconnected J → (0 : ℝ) ∈ J → γ 0 = y →
        (∀ t ∈ J, IsMIntegralCurveAt γ (canonicalField H) t) →
        ∀ t ∈ J, (γ t : ProductCotangent (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 2)) 2 1) ∈ K :=
  confinement_of_comparison o₁ o₂ hH y

end SphereCircle

end Taghavi.ProductTransfer
