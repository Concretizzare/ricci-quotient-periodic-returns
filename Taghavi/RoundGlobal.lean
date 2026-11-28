module

public import Taghavi.RoundTransfer

/-! # Global integral curves of the Ricci quotient of the round metric on `S² × S¹`

For every point `y` of the punctured cotangent bundle of `Sⁿ × Sᵐ` and every `H` that agrees
off the zero section with `A/(A+B) ∘ productLift`, the curve

  `γ y t = ambientToBundle (trajectory (productLift y) t)`

is a global integral curve of the canonical Hamiltonian field of `H`, as a map into the open
submanifold `punctured` (`isMIntegralCurve_puncturedCurve`), with `γ y 0 = y`
(`puncturedCurve_zero`), and it stays in one compact subset of the punctured bundle
(`puncturedCurve_confined`).

For `S² × S¹` and `H` the true Ricci quotient of the round product metric
(`RoundMetric.hH_sphereCircle`), this is `sphereCircle_global`.
-/

@[expose] public section
noncomputable section

namespace Taghavi.RoundGlobal
open Bundle Set Filter Function TopologicalSpace Metric Cotangent ProductLift ProductTransfer
open scoped Manifold Bundle Topology ContDiff

set_option backward.isDefEq.respectTransparency false

section Opens

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {U : Opens N}
  {E'' H'' X : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {L : ModelWithCorners ℝ E'' H''} [TopologicalSpace X] [ChartedSpace H'' X]

/-- **A map into an open subset has the manifold derivative of its composite with the
inclusion** (dual of `FieldRigidity.hasMFDerivAt_comp_val`). -/
theorem hasMFDerivAt_of_val {f : X → U} {x : X}
    {f' : TangentSpace L x →L[ℝ] TangentSpace J (f x : N)}
    (h : HasMFDerivAt L J (fun y => (f y : N)) x f') : HasMFDerivAt L J f x f' := by
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h.1, ?_⟩
  have hw : writtenInExtChartAt L J x f = writtenInExtChartAt L J x (fun y => (f y : N)) := rfl
  rw [hw]
  exact h.2

end Opens

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {n m : ℕ} [Fact (Module.finrank ℝ E = n + 1)] [Fact (Module.finrank ℝ F = m + 1)]
  (o₁ : sphere (0 : E) 1) (o₂ : sphere (0 : F) 1)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem positions_ne_zero {w : Amb E F} (h₁ : CompactProduct.OnSphere w.1)
    (h₂ : CompactProduct.OnSphere w.2) : w.1.1 ≠ 0 ∧ w.2.1 ≠ 0 :=
  ⟨fun h => by simpa [h] using h₁.1, fun h => by simpa [h] using h₂.1⟩

/-- **The inverse identification carries the ambient field back to the canonical field.** -/
theorem mfderiv_ambientToBundle_field {H : ProductCotangent E F n m → ℝ}
    (hH : ∀ z : ProductCotangent E F n m, z.2 ≠ 0 →
      H z = CompactProduct.hamiltonian (productLift o₁ o₂ z))
    {z : ProductCotangent E F n m} (hz : z.2 ≠ 0) :
    mfderiv 𝓘(ℝ, Amb E F) (BundleModel (ProdModel n m)) (ambientToBundle (n := n) (m := m) o₁ o₂)
        (productLift o₁ o₂ z) (CompactProduct.hamiltonianField (productLift o₁ o₂ z)) =
      SymplecticChart.hamField (ProdModel n m) H z := by
  obtain ⟨p₁, p₂⟩ := positions_ne_zero (productLift_mem o₁ o₂ z).1 (productLift_mem o₁ o₂ z).2
  have hA : MDifferentiableAt 𝓘(ℝ, Amb E F) (BundleModel (ProdModel n m))
      (ambientToBundle (n := n) (m := m) o₁ o₂) (productLift o₁ o₂ z) :=
    (contMDiffAt_ambientToBundle o₁ o₂ p₁ p₂).mdifferentiableAt (by simp)
  have hΨ : MDifferentiableAt (BundleModel (ProdModel n m)) 𝓘(ℝ, Amb E F) (productLift o₁ o₂) z :=
    (contMDiff_productLift o₁ o₂ z).mdifferentiableAt (by simp)
  have hid : ambientToBundle (n := n) (m := m) o₁ o₂ ∘ productLift o₁ o₂ = id :=
    funext (ambientToBundle_productLift o₁ o₂)
  have hc := mfderiv_comp z hA hΨ
  rw [hid, mfderiv_id] at hc
  have h : SymplecticChart.hamField (ProdModel n m) H z =
      mfderiv 𝓘(ℝ, Amb E F) (BundleModel (ProdModel n m)) (ambientToBundle (n := n) (m := m) o₁ o₂)
        (productLift o₁ o₂ z) (mfderiv (BundleModel (ProdModel n m)) 𝓘(ℝ, Amb E F)
          (productLift o₁ o₂) z (SymplecticChart.hamField (ProdModel n m) H z)) :=
    congrArg (fun L => L (SymplecticChart.hamField (ProdModel n m) H z)) hc
  rw [mfderiv_productLift_hamField o₁ o₂ hH hz] at h
  exact h.symm

/-- The explicit global curve: the ambient trajectory read back in the cotangent bundle. -/
def globalCurve (y : ProductCotangent E F n m) (t : ℝ) : ProductCotangent E F n m :=
  ambientToBundle o₁ o₂ (CompactProduct.trajectory (productLift o₁ o₂ y) t)

theorem trajectory_mem {y : ProductCotangent E F n m} (hy : y.2 ≠ 0) (t : ℝ) :
    CompactProduct.trajectory (productLift o₁ o₂ y) t ∈
      CompactProduct.speedLevel (CompactProduct.totalSpeed (productLift o₁ o₂ y)) :=
  (CompactProduct.trajectory_properties (productLift_mem_nonzeroPhase o₁ o₂ hy) t).1

theorem productLift_globalCurve {y : ProductCotangent E F n m} (hy : y.2 ≠ 0) (t : ℝ) :
    productLift o₁ o₂ (globalCurve o₁ o₂ y t) = CompactProduct.trajectory (productLift o₁ o₂ y) t :=
  productLift_ambientToBundle o₁ o₂ (trajectory_mem o₁ o₂ hy t).1.1 (trajectory_mem o₁ o₂ hy t).1.2

theorem globalCurve_ne_zero {y : ProductCotangent E F n m} (hy : y.2 ≠ 0) (t : ℝ) :
    (globalCurve o₁ o₂ y t).2 ≠ 0 := by
  apply ne_zero_of_totalSpeed_pos o₁ o₂
  rw [productLift_globalCurve o₁ o₂ hy, (trajectory_mem o₁ o₂ hy t).2]
  exact totalSpeed_pos o₁ o₂ hy

/-- The global curve as a map into the open submanifold `punctured`. -/
def puncturedCurve (y : Punctured E F n m) (t : ℝ) : Punctured E F n m :=
  ⟨globalCurve o₁ o₂ (y : ProductCotangent E F n m) t, globalCurve_ne_zero o₁ o₂ y.2 t⟩

/-- **Initial condition.** -/
theorem puncturedCurve_zero (y : Punctured E F n m) : puncturedCurve o₁ o₂ y 0 = y := by
  apply Subtype.ext
  change ambientToBundle o₁ o₂ (CompactProduct.trajectory (productLift o₁ o₂ _) 0) = _
  rw [CompactProduct.trajectory_zero, ambientToBundle_productLift]

/-- The derivative of the global curve in the cotangent bundle. -/
theorem hasMFDerivAt_globalCurve {H : ProductCotangent E F n m → ℝ}
    (hH : ∀ z : ProductCotangent E F n m, z.2 ≠ 0 →
      H z = CompactProduct.hamiltonian (productLift o₁ o₂ z))
    {y : ProductCotangent E F n m} (hy : y.2 ≠ 0) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (BundleModel (ProdModel n m)) (globalCurve o₁ o₂ y) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (SymplecticChart.hamField (ProdModel n m) H (globalCurve o₁ o₂ y t))) := by
  set w := CompactProduct.trajectory (productLift o₁ o₂ y)
  have hw : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Amb E F) w t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (CompactProduct.hamiltonianField (w t))) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr (hasDerivAt_iff_hasFDerivAt.mp
      (CompactProduct.trajectory_properties (productLift_mem_nonzeroPhase o₁ o₂ hy) t).2)
  obtain ⟨p₁, p₂⟩ := positions_ne_zero (trajectory_mem o₁ o₂ hy t).1.1
    (trajectory_mem o₁ o₂ hy t).1.2
  have hA : HasMFDerivAt 𝓘(ℝ, Amb E F) (BundleModel (ProdModel n m))
      (ambientToBundle (n := n) (m := m) o₁ o₂) (w t)
      (mfderiv 𝓘(ℝ, Amb E F) (BundleModel (ProdModel n m))
        (ambientToBundle (n := n) (m := m) o₁ o₂) (w t)) :=
    ((contMDiffAt_ambientToBundle o₁ o₂ p₁ p₂).mdifferentiableAt (by simp)).hasMFDerivAt
  refine (hA.comp t hw).congr_mfderiv ?_
  apply ContinuousLinearMap.ext_ring
  have key := mfderiv_ambientToBundle_field o₁ o₂ hH (globalCurve_ne_zero o₁ o₂ hy t)
  rw [productLift_globalCurve o₁ o₂ hy] at key
  change mfderiv 𝓘(ℝ, Amb E F) (BundleModel (ProdModel n m))
      (ambientToBundle (n := n) (m := m) o₁ o₂) (w t)
      ((1 : ℝ →L[ℝ] ℝ) 1 • CompactProduct.hamiltonianField (w t)) =
    (1 : ℝ →L[ℝ] ℝ) 1 • SymplecticChart.hamField (ProdModel n m) H (globalCurve o₁ o₂ y t)
  rw [ContinuousLinearMap.map_smul, key]

/-- **Global integral curve**, as a map into the open submanifold `punctured`. -/
theorem isMIntegralCurve_puncturedCurve {H : ProductCotangent E F n m → ℝ}
    (hH : ∀ z : ProductCotangent E F n m, z.2 ≠ 0 →
      H z = CompactProduct.hamiltonian (productLift o₁ o₂ z))
    (y : Punctured E F n m) :
    IsMIntegralCurve (puncturedCurve o₁ o₂ y) (canonicalField H) := fun t =>
  hasMFDerivAt_of_val (U := FieldRigidity.punctured (ProdModel n m) (M := SphereProduct E F))
    (f := puncturedCurve o₁ o₂ y) (hasMFDerivAt_globalCurve o₁ o₂ hH y.2 t)

/-- **Compact confinement of the global curve**, reusing `confinement_of_comparison` on the
time interval `univ`. -/
theorem puncturedCurve_confined {H : ProductCotangent E F n m → ℝ}
    (hH : ∀ z : ProductCotangent E F n m, z.2 ≠ 0 →
      H z = CompactProduct.hamiltonian (productLift o₁ o₂ z))
    (y : Punctured E F n m) :
    ∃ K : Set (ProductCotangent E F n m), IsCompact K ∧
      K ⊆ (Punctured E F n m : Set (ProductCotangent E F n m)) ∧
      ∀ t, (puncturedCurve o₁ o₂ y t : ProductCotangent E F n m) ∈ K := by
  obtain ⟨K, hK, hKsub, -, hγ⟩ := confinement_of_comparison o₁ o₂ hH y
  exact ⟨K, hK, hKsub, fun t => hγ _ univ isOpen_univ isPreconnected_univ (mem_univ 0)
    (puncturedCurve_zero o₁ o₂ y)
    (fun s _ => (isMIntegralCurve_puncturedCurve o₁ o₂ hH y).isMIntegralCurveAt s) t (mem_univ t)⟩

/-- Existence for all times with compact confinement, for every `H` comparable to
`A/(A+B) ∘ productLift` off the zero section. -/
theorem global_of_comparison {H : ProductCotangent E F n m → ℝ}
    (hH : ∀ z : ProductCotangent E F n m, z.2 ≠ 0 →
      H z = CompactProduct.hamiltonian (productLift o₁ o₂ z))
    (y : Punctured E F n m) :
    ∃ γ : ℝ → Punctured E F n m, γ 0 = y ∧ IsMIntegralCurve γ (canonicalField H) ∧
      ∃ K : Set (ProductCotangent E F n m), IsCompact K ∧
        K ⊆ (Punctured E F n m : Set (ProductCotangent E F n m)) ∧
        ∀ t, (γ t : ProductCotangent E F n m) ∈ K :=
  ⟨puncturedCurve o₁ o₂ y, puncturedCurve_zero o₁ o₂ y,
    isMIntegralCurve_puncturedCurve o₁ o₂ hH y, puncturedCurve_confined o₁ o₂ hH y⟩

/-! ## The round metric on `Sⁿ × Sᵐ`: an affine function of `A/(A+B)` -/

/-- On nonzero covectors the Ricci quotient of the round metric on `Sⁿ × Sᵐ` is
`(m - 1) + (n - m) · A/(A+B) ∘ productLift`. -/
theorem roundHamiltonian_affine (z : ProductCotangent E F n m) (hz : z.2 ≠ 0) :
    Musical.hamiltonian (ProdModel n m) (RicciTensor.metricRicci (ProdModel n m)) z =
      ((m : ℝ) - 1) + ((n : ℝ) - m) * CompactProduct.hamiltonian (productLift o₁ o₂ z) := by
  rw [RoundMetric.hamiltonian_eq o₁ o₂ z]
  have hpos := totalSpeed_pos o₁ o₂ hz
  simp only [CompactProduct.hamiltonian, CompactProduct.totalSpeed,
    CompactProduct.squaredSpeed] at hpos ⊢
  field_simp
  ring

/-- The canonical field is linear under affine changes of `H` off the zero section. -/
theorem hamField_affine {H H₀ : ProductCotangent E F n m → ℝ} (a k : ℝ)
    (hHH : ∀ z : ProductCotangent E F n m, z.2 ≠ 0 → H z = a + k * H₀ z)
    {z : ProductCotangent E F n m} (hz : z.2 ≠ 0)
    (hd : DifferentiableAt ℝ (H₀ ∘ (extChartAt (BundleModel (ProdModel n m)) z).symm)
      (extChartAt (BundleModel (ProdModel n m)) z z)) :
    SymplecticChart.hamField (ProdModel n m) H z =
      k • SymplecticChart.hamField (ProdModel n m) H₀ z := by
  set c := extChartAt (BundleModel (ProdModel n m)) z
  have hzz : c.symm (c z) = z := c.left_inv (mem_extChartAt_source z)
  have hmem : ∀ᶠ x in 𝓝 (c z), (c.symm x).2 ≠ 0 :=
    (continuousAt_extChartAt_symm z).preimage_mem_nhds
      ((FieldRigidity.isOpen_punctured (ProdModel n m)).mem_nhds (by
        change (c.symm (c z)).2 ≠ 0
        rw [hzz]; exact hz))
  have ev : H ∘ c.symm =ᶠ[𝓝 (c z)] fun x => a + k * (H₀ ∘ c.symm) x := by
    filter_upwards [hmem] with x hx
    exact hHH _ hx
  have hf : fderiv ℝ (H ∘ c.symm) (c z) = k • fderiv ℝ (H₀ ∘ c.symm) (c z) := by
    rw [ev.fderiv_eq, fderiv_const_add, fderiv_const_mul hd]
  simp only [SymplecticChart.hamField, SymplecticChart.chartField]
  rw [hf, map_smul]

/-- `A/(A+B) ∘ productLift` is differentiable in the chart centred at a nonzero covector. -/
theorem differentiableAt_ambientHamiltonian_chart {z : ProductCotangent E F n m} (hz : z.2 ≠ 0) :
    DifferentiableAt ℝ ((CompactProduct.hamiltonian ∘ productLift o₁ o₂) ∘
      (extChartAt (BundleModel (ProdModel n m)) z).symm)
      (extChartAt (BundleModel (ProdModel n m)) z z) := by
  set c := extChartAt (BundleModel (ProdModel n m)) z
  have hzz : c.symm (c z) = z := c.left_inv (mem_extChartAt_source z)
  have hx := mem_target (n := n) (m := m) (E := E) (F := F) z
  have hd : DifferentiableAt ℝ (productLift o₁ o₂ ∘ c.symm) (c z) :=
    (contMDiffAt_iff_contDiffAt.mp ((contMDiff_productLift o₁ o₂ _).comp _
      (SymplecticChart.contMDiffAt_chart_symm (ProdModel n m) z hx))).differentiableAt (by simp)
  have hval : (productLift o₁ o₂ ∘ c.symm) (c z) = productLift o₁ o₂ z := by
    simp only [Function.comp_apply]; rw [hzz]
  have hdh : DifferentiableAt ℝ CompactProduct.hamiltonian
      ((productLift o₁ o₂ ∘ c.symm) (c z)) := by
    rw [hval]; exact differentiableAt_hamiltonian (totalSpeed_pos o₁ o₂ hz)
  exact hdh.comp (c z) hd

/-- **`Sⁿ × Sᵐ`, true Ricci quotient of the round product metric.** The curve
`t ↦ puncturedCurve y ((n - m) t)` is a global integral curve (as a map into `punctured`),
starts at `y`, and stays in a compact subset of the punctured bundle. For `n = m` the field
vanishes and the curve is constant. -/
theorem sphereProduct_round_global (y : Punctured E F n m) :
    (puncturedCurve o₁ o₂ y ∘ (· * ((n : ℝ) - m))) 0 = y ∧
      IsMIntegralCurve (puncturedCurve o₁ o₂ y ∘ (· * ((n : ℝ) - m)))
        (canonicalField
          (Musical.hamiltonian (ProdModel n m) (RicciTensor.metricRicci (ProdModel n m)))) ∧
      ∃ K : Set (ProductCotangent E F n m), IsCompact K ∧
        K ⊆ (Punctured E F n m : Set (ProductCotangent E F n m)) ∧
        ∀ t, ((puncturedCurve o₁ o₂ y ∘ (· * ((n : ℝ) - m))) t : ProductCotangent E F n m) ∈ K := by
  have hH₀ : ∀ z : ProductCotangent E F n m, z.2 ≠ 0 →
      (CompactProduct.hamiltonian ∘ productLift o₁ o₂) z =
        CompactProduct.hamiltonian (productLift o₁ o₂ z) := fun _ _ => rfl
  have hfield (z : Punctured E F n m) : canonicalField
      (Musical.hamiltonian (ProdModel n m) (RicciTensor.metricRicci (ProdModel n m))) z =
      ((n : ℝ) - m) • canonicalField (CompactProduct.hamiltonian ∘ productLift o₁ o₂) z :=
    hamField_affine _ _ (roundHamiltonian_affine o₁ o₂) z.2
      (differentiableAt_ambientHamiltonian_chart o₁ o₂ z.2)
  obtain ⟨K, hK, hKsub, hγK⟩ := puncturedCurve_confined o₁ o₂ hH₀ y
  refine ⟨?_, ?_, K, hK, hKsub, fun t => hγK _⟩
  · change puncturedCurve o₁ o₂ y (0 * _) = y
    rw [zero_mul, puncturedCurve_zero]
  · intro t
    rw [hfield]
    exact (isMIntegralCurve_puncturedCurve o₁ o₂ hH₀ y).comp_mul ((n : ℝ) - m) t

section SphereCircle

local instance factThree : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩
local instance factTwo : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨by simp⟩

/-- **`S² × S¹`, true Ricci quotient of the round product metric.** From every point `y` of the
punctured cotangent bundle the explicit curve `puncturedCurve o₁ o₂ y` is a global integral curve
(all `t ∈ ℝ`, as a map into the open submanifold `punctured`) of the canonical Hamiltonian field
of `H = Ric(ξ♯, ξ♯) / |ξ♯|²`, starts at `y`, and stays in a compact subset of the punctured
bundle. -/
theorem sphereCircle_global
    (o₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (o₂ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (y : Punctured (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1) :
    puncturedCurve o₁ o₂ y 0 = y ∧
      IsMIntegralCurve (puncturedCurve o₁ o₂ y) (canonicalField
        (Musical.hamiltonian (ProdModel 2 1) (RicciTensor.metricRicci (ProdModel 2 1)))) ∧
      ∃ K : Set (ProductCotangent (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1),
        IsCompact K ∧
        K ⊆ (Punctured (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1 :
          Set (ProductCotangent (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1)) ∧
        ∀ t, (puncturedCurve o₁ o₂ y t :
          ProductCotangent (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1) ∈ K :=
  ⟨puncturedCurve_zero o₁ o₂ y,
    isMIntegralCurve_puncturedCurve o₁ o₂ (RoundMetric.hH_sphereCircle o₁ o₂) y,
    puncturedCurve_confined o₁ o₂ (RoundMetric.hH_sphereCircle o₁ o₂) y⟩

end SphereCircle

end Taghavi.RoundGlobal
