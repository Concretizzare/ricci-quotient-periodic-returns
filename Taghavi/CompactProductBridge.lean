module

public import Taghavi.CompactProduct
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! # The round phase space as an ambient constraint

The sphere phase constraints define a regular level. The differential of the
standard sphere inclusion and Riesz representation identify each intrinsic
cotangent fiber with the allowed ambient momentum vectors.
-/

@[expose] public section

noncomputable section

namespace Taghavi.CompactProduct

open scoped InnerProductSpace Manifold Bundle ContDiff
open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The common zero level is the ambient phase constraint `OnSphere`. -/
def sphereConstraint (z : E × E) : ℝ × ℝ :=
  (‖z.1‖ ^ 2 - 1, ⟪z.1, z.2⟫_ℝ)

theorem contDiff_sphereConstraint : ContDiff ℝ ∞ (sphereConstraint : E × E → ℝ × ℝ) := by
  have h₁ : ContDiff ℝ ∞ (Prod.fst : E × E → E) := contDiff_fst
  have h₂ : ContDiff ℝ ∞ (Prod.snd : E × E → E) := contDiff_snd
  exact ((h₁.norm_sq ℝ).sub contDiff_const).prodMk (h₁.inner ℝ h₂)

theorem sphereConstraint_zero_iff (z : E × E) : sphereConstraint z = 0 ↔ OnSphere z := by
  change (‖z.1‖ ^ 2 - 1, ⟪z.1, z.2⟫_ℝ) = (0, 0) ↔ _
  rw [Prod.mk.injEq, sub_eq_zero]
  constructor
  · intro ⟨h, hp⟩
    exact ⟨by nlinarith [norm_nonneg z.1], hp⟩
  · intro ⟨h, hp⟩
    simp [h, hp]

/-- Differential of the sphere phase constraints. -/
def sphereConstraintDeriv (z : E × E) : E × E →L[ℝ] ℝ × ℝ :=
  let first := ContinuousLinearMap.fst ℝ E E
  let second := ContinuousLinearMap.snd ℝ E E
  (2 • (innerSL ℝ z.1).comp first).prod
    ((innerSL ℝ z.2).comp first + (innerSL ℝ z.1).comp second)

@[simp] theorem sphereConstraintDeriv_apply (z w : E × E) :
    sphereConstraintDeriv z w =
      (2 * ⟪z.1, w.1⟫_ℝ, ⟪z.2, w.1⟫_ℝ + ⟪z.1, w.2⟫_ℝ) := by
  simp [sphereConstraintDeriv, two_nsmul, two_mul]

theorem hasFDerivAt_sphereConstraint (z : E × E) :
    HasFDerivAt sphereConstraint (sphereConstraintDeriv z) z := by
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  have hn := h₁.norm_sq.sub_const 1
  have hi := h₁.inner ℝ h₂
  convert hn.prodMk hi using 2
  · rfl
  · apply ContinuousLinearMap.ext
    intro w
    rw [sphereConstraintDeriv_apply]
    simp [fderivInnerCLM_apply, real_inner_comm, add_comm]

/-- The linearized constraint is precisely the kernel of the differential. -/
theorem sphereConstraintDeriv_zero_iff (z w : E × E) :
    sphereConstraintDeriv z w = 0 ↔ TangentAt z w := by
  rw [sphereConstraintDeriv_apply]
  change (2 * ⟪z.1, w.1⟫_ℝ, ⟪z.2, w.1⟫_ℝ + ⟪z.1, w.2⟫_ℝ) = (0, 0) ↔ _
  rw [Prod.mk.injEq, mul_eq_zero, or_iff_right (by norm_num : ¬ (2 : ℝ) = 0),
    add_comm, TangentAt]

/-- The two constraints are independent at every point of their common zero level. -/
theorem surjective_sphereConstraintDeriv {z : E × E} (hz : OnSphere z) :
    Function.Surjective (sphereConstraintDeriv z) := by
  intro y
  refine ⟨((y.1 / 2) • z.1, y.2 • z.1), ?_⟩
  have horth : ⟪z.2, z.1⟫_ℝ = 0 := (real_inner_comm _ _).trans hz.2
  apply Prod.ext
  · simp [real_inner_smul_right, hz.1]
    ring
  · simp [real_inner_smul_right, horth, hz.1]

section Sphere

open scoped Topology
open Submodule

variable [FiniteDimensional ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

/-- The derivative of sphere inclusion takes values in the orthogonal hyperplane. -/
def sphereTangentAmbient (q : sphere (0 : E) 1) :
    TangentSpace (𝓡 n) q ≃L[ℝ] (ℝ ∙ (q : E))ᗮ :=
  let incl := mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) q
  ((LinearEquiv.ofInjective incl.toLinearMap (injective_mvfderiv_subtypeVal_sphere (n := n) q)).trans
    (LinearEquiv.ofEq _ _ (range_mvfderiv_subtypeVal (n := n) q))).toContinuousLinearEquiv

omit [FiniteDimensional ℝ E] in
@[simp] theorem sphereTangentAmbient_coe (q : sphere (0 : E) 1)
    (w : TangentSpace (𝓡 n) q) :
    (sphereTangentAmbient q w : E) = mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) q w :=
  rfl

/-- Restriction of the ambient inner-product covector to the sphere tangent space. -/
def sphereCotangentAmbient (q : sphere (0 : E) 1) :
    (ℝ ∙ (q : E))ᗮ ≃L[ℝ] Cotangent.Fiber (𝓡 n) q :=
  (InnerProductSpace.toDual ℝ _).toContinuousLinearEquiv.trans
    ((sphereTangentAmbient q).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))

/-- The ambient Liouville evaluation agrees with covector restriction on each fiber. -/
theorem sphereCotangentAmbient_apply (q : sphere (0 : E) 1) (p : (ℝ ∙ (q : E))ᗮ)
    (w : TangentSpace (𝓡 n) q) :
    sphereCotangentAmbient q p w =
      Cotangent.theta ((q : E), innerSL ℝ (p : E))
        (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) q w, 0) := by
  simp [sphereCotangentAmbient, InnerProductSpace.toDual_apply_apply]

/-- Recover the unique orthogonal ambient momentum of an intrinsic covector. -/
def sphereAmbientLift (z : Cotangent.BundleSpace (𝓡 n) (sphere (0 : E) 1)) : E × E :=
  ((z.1 : E), ((sphereCotangentAmbient z.1).symm z.2 : E))

theorem sphereAmbientLift_onSphere (z : Cotangent.BundleSpace (𝓡 n) (sphere (0 : E) 1)) :
    OnSphere (sphereAmbientLift z) := by
  constructor
  · simp [sphereAmbientLift]
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (((sphereCotangentAmbient z.1).symm z.2).property)

theorem sphereAmbientLift_injective : Function.Injective
    (sphereAmbientLift : Cotangent.BundleSpace (𝓡 n) (sphere (0 : E) 1) → E × E) := by
  rintro ⟨q, p⟩ ⟨r, s⟩ h
  have eq : q = r := Subtype.ext (congrArg Prod.fst h)
  subst r
  apply congrArg (Bundle.TotalSpace.mk q)
  apply (sphereCotangentAmbient q).symm.injective
  exact Subtype.ext (congrArg Prod.snd h)

theorem sphereAmbientLift_range :
    Set.range (sphereAmbientLift : Cotangent.BundleSpace (𝓡 n) (sphere (0 : E) 1) → E × E) =
      {z | OnSphere z} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact sphereAmbientLift_onSphere w
  · intro hz
    let q : sphere (0 : E) 1 := ⟨z.1, by simpa [mem_sphere, dist_zero_right] using hz.1⟩
    let p : (ℝ ∙ (q : E))ᗮ := ⟨z.2, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hz.2⟩
    refine ⟨⟨q, sphereCotangentAmbient q p⟩, ?_⟩
    change (z.1, ((sphereCotangentAmbient q).symm (sphereCotangentAmbient q p) : E)) = z
    simp [p]

/-- The ambient base position of an intrinsic sphere cotangent vector. -/
def spherePosition (z : Cotangent.BundleSpace (𝓡 n) (sphere (0 : E) 1)) : E := z.1

/-- Intrinsic and ambient tautological evaluation agree on every intrinsic
bundle tangent. Only the derivative of the base position enters this formula. -/
theorem sphereTautological_eq_ambient
    (z : Cotangent.BundleSpace (𝓡 n) (sphere (0 : E) 1))
    (w : TangentSpace (Cotangent.BundleModel (𝓡 n)) z) :
    Cotangent.tautological (𝓡 n) z w =
      ⟪(sphereAmbientLift z).2, mvfderiv (Cotangent.BundleModel (𝓡 n)) spherePosition z w⟫_ℝ := by
  let pr : Cotangent.BundleSpace (𝓡 n) (sphere (0 : E) 1) → sphere (0 : E) 1 :=
    π (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (Cotangent.Fiber (𝓡 n) : sphere (0 : E) 1 → Type)
  have hpr : MDifferentiableAt (Cotangent.BundleModel (𝓡 n)) (𝓡 n) pr z :=
    Bundle.mdifferentiableAt_proj _
  have hinc : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) z.1 :=
    (contMDiff_coe_sphere z.1).mdifferentiableAt one_ne_zero
  change z.2 (mfderiv (Cotangent.BundleModel (𝓡 n)) (𝓡 n) pr z w) =
    ⟪(sphereAmbientLift z).2, mvfderiv (Cotangent.BundleModel (𝓡 n))
      (((↑) : sphere (0 : E) 1 → E) ∘ pr) z w⟫_ℝ
  rw [mvfderiv_comp_apply z hinc hpr]
  have hp := sphereCotangentAmbient_apply z.1 ((sphereCotangentAmbient z.1).symm z.2)
    (mfderiv (Cotangent.BundleModel (𝓡 n)) (𝓡 n) pr z w)
  simpa only [ContinuousLinearEquiv.apply_symm_apply, Cotangent.theta_apply, innerSL_apply_apply,
    sphereAmbientLift, pr] using hp

end Sphere

end Taghavi.CompactProduct
