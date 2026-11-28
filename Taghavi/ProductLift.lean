module

public import Taghavi.PhaseLift
public import Taghavi.CompactProductBridge

/-! # Phase identification for a product of two round spheres

`M = Sⁿ × Sᵐ ⊆ E × F`. The radial retraction `x ↦ x/‖x‖` on each factor gives, by
`PhaseLift`, a smooth ambient momentum. Its orthogonal projection gives

  `productLift : T*(Sⁿ × Sᵐ) → (E × E) × (F × F)`,

the ambient model of `CompactProduct`. We prove:

* `contMDiff_productLift`: `productLift` is `C^∞`;
* `productLift_mem`: it lands in the product of the two sphere phase sets (`OnSphere`);
* `pairing_comp_mfderiv_incl`: the ambient momenta restrict to the given covector;
* `ambientToBundle`: an explicit inverse, continuous on the constraint set, with
  `ambientToBundle_productLift` (left inverse) and `productLift_ambientToBundle`
  (right inverse on the constraint set);
* `omega_productLift_chart`: in every standard cotangent chart, `productLift` pulls the
  ambient constrained form `ambientOmega ⊕ ambientOmega` back to the canonical `ω`.
-/

@[expose] public section
noncomputable section
namespace Taghavi.ProductLift
open Bundle Set Filter Function Cotangent Metric TopologicalSpace
open scoped Manifold Bundle Topology ContDiff InnerProductSpace

/-! ## The radial retraction -/

attribute [local instance] Classical.propDecidable

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Ambient points off the origin. -/
def offZero (E : Type*) [NormedAddCommGroup E] : Opens E := ⟨{x | x ≠ 0}, isOpen_ne⟩

theorem contDiffAt_normalize {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : E => ‖y‖⁻¹ • y) x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

theorem norm_normalize {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

variable [FiniteDimensional ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

/-- Normalization, as a map into the sphere manifold. -/
def radialOn : offZero E → sphere (0 : E) 1 :=
  Set.codRestrict (fun x : offZero E => ‖(x : E)‖⁻¹ • (x : E)) _
    (fun x => by simpa using norm_normalize x.2)

theorem contMDiff_radialOn : ContMDiff 𝓘(ℝ, E) (𝓡 n) ∞ (radialOn (E := E)) :=
  ContMDiff.codRestrict_sphere
    (fun x => (contDiffAt_normalize x.2).contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt) _

/-- Points of `E`, with the origin sent to a chosen unit vector. -/
def toOff (o : sphere (0 : E) 1) (x : E) : offZero E :=
  if h : x = 0 then ⟨o, ne_zero_of_mem_unit_sphere o⟩ else ⟨x, h⟩

/-- The radial retraction onto the unit sphere (with a junk value at the origin). -/
def radial (o : sphere (0 : E) 1) (x : E) : sphere (0 : E) 1 := radialOn (toOff o x)

theorem radial_coe_of_ne {o : sphere (0 : E) 1} {x : E} (hx : x ≠ 0) :
    (radial o x : E) = ‖x‖⁻¹ • x := by
  simp [radial, toOff, hx, radialOn]

theorem radial_sphere (o q : sphere (0 : E) 1) : radial o q = q := by
  apply Subtype.ext
  rw [radial_coe_of_ne (ne_zero_of_mem_unit_sphere q)]
  simp

theorem contMDiffAt_radial (o : sphere (0 : E) 1) {x : E} (hx : x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E) (𝓡 n) ∞ (radial o) x := by
  have hoff : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (toOff o) x := by
    apply FieldRigidity.contMDiffAt_of_val
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simp [toOff, show y ≠ 0 from hy]
  exact (contMDiff_radialOn (toOff o x)).comp x hoff

end Radial

/-! ## The product -/

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {n m : ℕ} [Fact (Module.finrank ℝ E = n + 1)] [Fact (Module.finrank ℝ F = m + 1)]

/-- The product manifold `Sⁿ × Sᵐ`. -/
abbrev SphereProduct (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] :=
  sphere (0 : E) 1 × sphere (0 : F) 1

/-- Its model with corners. -/
abbrev ProdModel (n m : ℕ) := (𝓡 n).prod (𝓡 m)

/-- The intrinsic cotangent bundle of the product. -/
abbrev ProductCotangent (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (n m : ℕ)
    [Fact (Module.finrank ℝ E = n + 1)] [Fact (Module.finrank ℝ F = m + 1)] :=
  BundleSpace (ProdModel n m) (SphereProduct E F)

/-- The inclusion `Sⁿ × Sᵐ → E × F`. -/
def incl (y : SphereProduct E F) : E × F := ((y.1 : E), (y.2 : F))

/-- The product of the radial retractions. -/
def retr (o₁ : sphere (0 : E) 1) (o₂ : sphere (0 : F) 1) (x : E × F) : SphereProduct E F :=
  (radial o₁ x.1, radial o₂ x.2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem incl_ne_zero (y : SphereProduct E F) : (incl y).1 ≠ 0 ∧ (incl y).2 ≠ 0 :=
  ⟨ne_zero_of_mem_unit_sphere y.1, ne_zero_of_mem_unit_sphere y.2⟩

theorem contMDiff_incl : ContMDiff (ProdModel n m) 𝓘(ℝ, E × F) ∞ (incl (E := E) (F := F)) :=
  (contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)

theorem contMDiffAt_retr (o₁ : sphere (0 : E) 1) (o₂ : sphere (0 : F) 1) {x : E × F}
    (h₁ : x.1 ≠ 0) (h₂ : x.2 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E × F) (ProdModel n m) ∞ (retr o₁ o₂) x :=
  ((contMDiffAt_radial o₁ h₁).comp x contDiff_fst.contMDiff.contMDiffAt).prodMk
    ((contMDiffAt_radial o₂ h₂).comp x contDiff_snd.contMDiff.contMDiffAt)

theorem retr_incl (o₁ : sphere (0 : E) 1) (o₂ : sphere (0 : F) 1) (y : SphereProduct E F) :
    retr o₁ o₂ (incl y) = y := by
  simp [retr, incl, radial_sphere]

/-- Orthogonal projection onto the hyperplane orthogonal to `q` (for unit `q`). -/
def projOrth {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] (q p : G) : G :=
  p - ⟪q, p⟫_ℝ • q

theorem contDiff_projOrth {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] :
    ContDiff ℝ ∞ (fun x : G × G => projOrth x.1 x.2) :=
  contDiff_snd.sub ((contDiff_fst.inner ℝ contDiff_snd).smul contDiff_fst)

theorem inner_projOrth {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {q : G}
    (hq : ‖q‖ = 1) (p : G) : ⟪q, projOrth q p⟫_ℝ = 0 := by
  simp [projOrth, inner_sub_right, real_inner_smul_right, hq]

theorem projOrth_inner_of_orth {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {q v : G} (hv : ⟪q, v⟫_ℝ = 0) (p : G) : ⟪projOrth q p, v⟫_ℝ = ⟪p, v⟫_ℝ := by
  simp [projOrth, inner_sub_left, real_inner_smul_left, hv]

theorem projOrth_of_orth {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {q p : G} (hp : ⟪q, p⟫_ℝ = 0) : projOrth q p = p := by
  simp [projOrth, hp]

/-- The Riesz isomorphism `G* ≃ G`. -/
abbrev riesz (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] :
    (G →L[ℝ] ℝ) ≃L[ℝ] G :=
  (InnerProductSpace.toDual ℝ G).symm.toContinuousLinearEquiv

theorem inner_riesz {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (y : G →L[ℝ] ℝ) (x : G) : ⟪riesz G y, x⟫_ℝ = y x :=
  InnerProductSpace.toDual_symm_apply

/-- The pulled-back ambient momentum on `E × F`. -/
abbrev momentum (o₁ : sphere (0 : E) 1) (o₂ : sphere (0 : F) 1)
    (z : ProductCotangent E F n m) : E × F →L[ℝ] ℝ :=
  PhaseLift.pullCovector (ProdModel n m) incl (retr o₁ o₂) z

/-- **The phase identification** `T*(Sⁿ × Sᵐ) → (E × E) × (F × F)`. -/
def productLift (o₁ : sphere (0 : E) 1) (o₂ : sphere (0 : F) 1)
    (z : ProductCotangent E F n m) : (E × E) × (F × F) :=
  (((z.1.1 : E), projOrth (z.1.1 : E)
      (riesz E ((momentum o₁ o₂ z).comp (ContinuousLinearMap.inl ℝ E F)))),
   ((z.1.2 : F), projOrth (z.1.2 : F)
      (riesz F ((momentum o₁ o₂ z).comp (ContinuousLinearMap.inr ℝ E F)))))

section Lift

variable (o₁ : sphere (0 : E) 1) (o₂ : sphere (0 : F) 1)

theorem contMDiff_momentum :
    ContMDiff (BundleModel (ProdModel n m)) 𝓘(ℝ, E × F →L[ℝ] ℝ) ∞ (momentum (n := n) (m := m) o₁ o₂) :=
  PhaseLift.contMDiffAt_pullCovector contMDiff_incl
    (fun y => contMDiffAt_retr o₁ o₂ (incl_ne_zero y).1 (incl_ne_zero y).2) (retr_incl o₁ o₂)

set_option backward.isDefEq.respectTransparency false in
/-- **The phase identification is `C^∞`.** -/
theorem contMDiff_productLift :
    ContMDiff (BundleModel (ProdModel n m)) 𝓘(ℝ, (E × E) × (F × F)) ∞
      (productLift (n := n) (m := m) o₁ o₂) := by
  intro z
  have hα := contMDiff_momentum (n := n) (m := m) o₁ o₂ z
  have hpr : ContMDiffAt (BundleModel (ProdModel n m)) (ProdModel n m) ∞
      (fun z : ProductCotangent E F n m => z.1) z := Bundle.contMDiffAt_proj _
  have hq : ContMDiffAt (BundleModel (ProdModel n m)) 𝓘(ℝ, E) ∞
      (fun z : ProductCotangent E F n m => (z.1.1 : E)) z :=
    contMDiff_coe_sphere.contMDiffAt.comp z (contMDiffAt_fst.comp z hpr)
  have hk : ContMDiffAt (BundleModel (ProdModel n m)) 𝓘(ℝ, F) ∞
      (fun z : ProductCotangent E F n m => (z.1.2 : F)) z :=
    contMDiff_coe_sphere.contMDiffAt.comp z (contMDiffAt_snd.comp z hpr)
  have ha : ContMDiffAt (BundleModel (ProdModel n m)) 𝓘(ℝ, E) ∞
      (fun z => riesz E ((momentum o₁ o₂ z).comp (ContinuousLinearMap.inl ℝ E F))) z :=
    (riesz E).contDiff.contMDiff.contMDiffAt.comp z (hα.clm_comp contMDiffAt_const)
  have hb : ContMDiffAt (BundleModel (ProdModel n m)) 𝓘(ℝ, F) ∞
      (fun z => riesz F ((momentum o₁ o₂ z).comp (ContinuousLinearMap.inr ℝ E F))) z :=
    (riesz F).contDiff.contMDiff.contMDiffAt.comp z (hα.clm_comp contMDiffAt_const)
  have hp₁ := contDiff_projOrth.contMDiff.contMDiffAt.comp z (hq.prodMk_space ha)
  have hp₂ := contDiff_projOrth.contMDiff.contMDiffAt.comp z (hk.prodMk_space hb)
  exact (hq.prodMk_space hp₁).prodMk_space (hk.prodMk_space hp₂)

/-- **The phase identification lands in the constraint set.** -/
theorem productLift_mem (z : ProductCotangent E F n m) :
    CompactProduct.OnSphere (productLift o₁ o₂ z).1 ∧
      CompactProduct.OnSphere (productLift o₁ o₂ z).2 := by
  have h₁ : ‖(z.1.1 : E)‖ = 1 := by simp
  have h₂ : ‖(z.1.2 : F)‖ = 1 := by simp
  exact ⟨⟨h₁, inner_projOrth h₁ _⟩, ⟨h₂, inner_projOrth h₂ _⟩⟩

end Lift

theorem riesz_symm_apply {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] (p x : G) : (riesz G).symm p x = ⟪p, x⟫_ℝ := rfl

theorem riesz_riesz_symm {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] (p : G) : riesz G ((riesz G).symm p) = p :=
  (riesz G).apply_symm_apply p

/-- The ambient covector on `E × F` of an ambient phase point. -/
def pairing (w : (E × E) × (F × F)) : E × F →L[ℝ] ℝ :=
  ((riesz E).symm w.1.2).comp (ContinuousLinearMap.fst ℝ E F) +
    ((riesz F).symm w.2.2).comp (ContinuousLinearMap.snd ℝ E F)

omit [Fact (Module.finrank ℝ E = n + 1)] [Fact (Module.finrank ℝ F = m + 1)] in
@[simp] theorem pairing_apply (w : (E × E) × (F × F)) (v : E × F) :
    pairing w v = ⟪w.1.2, v.1⟫_ℝ + ⟪w.2.2, v.2⟫_ℝ := rfl

omit [Fact (Module.finrank ℝ E = n + 1)] [Fact (Module.finrank ℝ F = m + 1)] in
theorem contDiff_pairing : ContDiff ℝ ∞ (pairing (E := E) (F := F)) := by
  have h₁ : ContDiff ℝ ∞ (fun w : (E × E) × (F × F) => (riesz E).symm w.1.2) :=
    (riesz E).symm.contDiff.comp (contDiff_snd.comp contDiff_fst)
  have h₂ : ContDiff ℝ ∞ (fun w : (E × E) × (F × F) => (riesz F).symm w.2.2) :=
    (riesz F).symm.contDiff.comp (contDiff_snd.comp contDiff_snd)
  exact (h₁.clm_comp contDiff_const).add (h₂.clm_comp contDiff_const)

/-- The differential of the inclusion, with ambient codomain. -/
def dIncl (y : SphereProduct E F) : TangentSpace (ProdModel n m) y →L[ℝ] E × F :=
  mfderiv (ProdModel n m) 𝓘(ℝ, E × F) incl y

/-- A function constant on the product of spheres has zero derivative along it. -/
theorem fderiv_incl_eq_zero {f : E × F → ℝ} {f' : E × F →L[ℝ] ℝ} {y : SphereProduct E F}
    (hf : HasFDerivAt f f' (incl y)) (hc : ∀ y', f (incl y') = f (incl y))
    (u : TangentSpace (ProdModel n m) y) :
    f' (dIncl y u) = 0 := by
  have h := mfderiv_comp y hf.differentiableAt.mdifferentiableAt
    ((contMDiff_incl (n := n) (m := m) y).mdifferentiableAt (by simp))
  have hconst : f ∘ incl = fun _ => f (incl y) := funext hc
  rw [hconst, mfderiv_const, mfderiv_eq_fderiv, hf.fderiv] at h
  exact (congrArg (fun L : TangentSpace (ProdModel n m) y →L[ℝ] ℝ => L u) h).symm

/-- Tangent vectors of the product of spheres are orthogonal to the position. -/
theorem inner_mfderiv_incl (y : SphereProduct E F) (u : TangentSpace (ProdModel n m) y) :
    ⟪(y.1 : E), (dIncl y u).1⟫_ℝ = 0 ∧ ⟪(y.2 : F), (dIncl y u).2⟫_ℝ = 0 := by
  have h₁ := fderiv_incl_eq_zero (f := fun v : E × F => ‖v.1‖ ^ 2) (y := y)
    (hasFDerivAt_fst (𝕜 := ℝ) (p := incl y)).norm_sq (fun y' => by simp [incl]) u
  have h₂ := fderiv_incl_eq_zero (f := fun v : E × F => ‖v.2‖ ^ 2) (y := y)
    (hasFDerivAt_snd (𝕜 := ℝ) (p := incl y)).norm_sq (fun y' => by simp [incl]) u
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply] at h₁ h₂
  exact ⟨(smul_eq_zero.mp h₁).resolve_left (by norm_num),
    (smul_eq_zero.mp h₂).resolve_left (by norm_num)⟩

section Inverse

variable (o₁ : sphere (0 : E) 1) (o₂ : sphere (0 : F) 1)

/-- **The ambient momenta restrict to the intrinsic covector.** -/
theorem pairing_productLift_comp (z : ProductCotangent E F n m) :
    (pairing (productLift o₁ o₂ z)).comp (dIncl z.1) = z.2 := by
  have hpull := PhaseLift.pullCovector_comp (contMDiff_incl (n := n) (m := m))
    (fun y => contMDiffAt_retr o₁ o₂ (incl_ne_zero y).1 (incl_ne_zero y).2) (retr_incl o₁ o₂) z
  apply ContinuousLinearMap.ext
  intro u
  set v := dIncl z.1 u with hv
  obtain ⟨h₁, h₂⟩ := inner_mfderiv_incl z.1 u
  rw [← hv] at h₁ h₂
  have hsplit : momentum o₁ o₂ z v =
      momentum o₁ o₂ z (ContinuousLinearMap.inl ℝ E F v.1) +
        momentum o₁ o₂ z (ContinuousLinearMap.inr ℝ E F v.2) := by
    rw [← map_add]
    congr 1
    ext <;> simp
  have hz : momentum o₁ o₂ z v = z.2 u := congrArg (fun L : _ →L[ℝ] ℝ => L u) hpull
  change pairing (productLift o₁ o₂ z) v = z.2 u
  rw [pairing_apply]
  change ⟪projOrth (z.1.1 : E) _, v.1⟫_ℝ + ⟪projOrth (z.1.2 : F) _, v.2⟫_ℝ = z.2 u
  rw [projOrth_inner_of_orth h₁, projOrth_inner_of_orth h₂, inner_riesz, inner_riesz]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← hsplit]
  exact hz

/-- **The inverse identification**, defined on the whole ambient space. -/
def ambientToBundle (w : (E × E) × (F × F)) : ProductCotangent E F n m :=
  PhaseLift.coLift (ProdModel n m) incl ((radial o₁ w.1.1, radial o₂ w.2.1), pairing w)

/-- **The inverse is `C^∞` near the constraint set** (where both positions are nonzero). -/
theorem contMDiffAt_ambientToBundle {w : (E × E) × (F × F)} (h₁ : w.1.1 ≠ 0) (h₂ : w.2.1 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, (E × E) × (F × F)) (BundleModel (ProdModel n m)) ∞
      (ambientToBundle (n := n) (m := m) o₁ o₂) w := by
  have hb : ContMDiffAt 𝓘(ℝ, (E × E) × (F × F)) (ProdModel n m) ∞
      (fun w : (E × E) × (F × F) => (radial o₁ w.1.1, radial o₂ w.2.1)) w :=
    ((contMDiffAt_radial o₁ h₁).comp w (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffAt).prodMk
      ((contMDiffAt_radial o₂ h₂).comp w (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffAt)
  exact ((PhaseLift.contMDiff_coLift (contMDiff_incl (E := E) (F := F) (n := n) (m := m)))
    ((radial o₁ w.1.1, radial o₂ w.2.1), pairing w)).comp w
    (hb.prodMk (contDiff_pairing (E := E) (F := F)).contMDiff.contMDiffAt)

/-- **Left inverse.** -/
theorem ambientToBundle_productLift (z : ProductCotangent E F n m) :
    ambientToBundle o₁ o₂ (productLift o₁ o₂ z) = z := by
  obtain ⟨⟨q, k⟩, ξ⟩ := z
  have hc := pairing_productLift_comp (n := n) (m := m) o₁ o₂ ⟨(q, k), ξ⟩
  change PhaseLift.coLift (ProdModel n m) incl
    ((radial o₁ (q : E), radial o₂ (k : F)), pairing (productLift o₁ o₂ ⟨(q, k), ξ⟩)) = _
  rw [radial_sphere, radial_sphere]
  exact congrArg (TotalSpace.mk (q, k)) hc

theorem productLift_injective :
    Function.Injective (productLift (n := n) (m := m) o₁ o₂) := fun z z' h => by
  rw [← ambientToBundle_productLift o₁ o₂ z, h, ambientToBundle_productLift]

/-- Derivative of the normalization at a unit vector: identity plus a radial term. -/
theorem hasFDerivAt_normalize {q : E} (hq : ‖q‖ = 1) :
    ∃ s : E →L[ℝ] ℝ, HasFDerivAt (fun x : E => ‖x‖⁻¹ • x)
      (ContinuousLinearMap.id ℝ E + s.smulRight q) q := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hs : DifferentiableAt ℝ (fun x : E => ‖x‖⁻¹) q :=
    ((contDiffAt_norm (n := 1) ℝ hq0).inv (norm_ne_zero_iff.mpr hq0)).differentiableAt
      one_ne_zero
  refine ⟨fderiv ℝ (fun x : E => ‖x‖⁻¹) q, ?_⟩
  have h : HasFDerivAt (fun x : E => ‖x‖⁻¹ • x)
      (‖q‖⁻¹ • ContinuousLinearMap.id ℝ E +
        (fderiv ℝ (fun x : E => ‖x‖⁻¹) q).smulRight q) q :=
    hs.hasFDerivAt.smul (hasFDerivAt_id q)
  rwa [hq, inv_one, one_smul] at h

set_option backward.isDefEq.respectTransparency false in
/-- The composite `ι ∘ r` differentiates to the normalization derivative. -/
theorem dIncl_mfderiv_retr (y : SphereProduct E F) (b : E) (d : F) :
    ∃ c₁ c₂ : ℝ, dIncl y (mfderiv 𝓘(ℝ, E × F) (ProdModel n m) (retr o₁ o₂) (incl y) (b, d)) =
      (b + c₁ • (y.1 : E), d + c₂ • (y.2 : F)) := by
  obtain ⟨s₁, h₁⟩ := hasFDerivAt_normalize (by simp : ‖(y.1 : E)‖ = 1)
  obtain ⟨s₂, h₂⟩ := hasFDerivAt_normalize (by simp : ‖(y.2 : F)‖ = 1)
  have hN := (h₁.comp (incl y) (hasFDerivAt_fst (𝕜 := ℝ) (p := incl y))).prodMk
    (h₂.comp (incl y) (hasFDerivAt_snd (𝕜 := ℝ) (p := incl y)))
  have ev : (incl ∘ retr o₁ o₂) =ᶠ[𝓝 (incl y)]
      fun x : E × F => (‖x.1‖⁻¹ • x.1, ‖x.2‖⁻¹ • x.2) := by
    filter_upwards [((isOpen_ne.preimage continuous_fst).inter
      (isOpen_ne.preimage continuous_snd)).mem_nhds (incl_ne_zero y)] with x hx
    simp only [Function.comp_apply, incl, retr]
    rw [radial_coe_of_ne hx.1, radial_coe_of_ne hx.2]
  have hchain := mfderiv_comp (incl y)
    ((contMDiff_incl (n := n) (m := m) _).mdifferentiableAt (by simp))
    ((contMDiffAt_retr (n := n) (m := m) o₁ o₂ (incl_ne_zero y).1
      (incl_ne_zero y).2).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, (hN.congr_of_eventuallyEq ev).fderiv, retr_incl] at hchain
  refine ⟨s₁ b, s₂ d, ?_⟩
  have := congrArg (fun L : E × F →L[ℝ] E × F => L (b, d)) hchain
  have h2 : (((ContinuousLinearMap.id ℝ E + s₁.smulRight (y.1 : E)).comp
      (ContinuousLinearMap.fst ℝ E F)).prod
      ((ContinuousLinearMap.id ℝ F + s₂.smulRight (y.2 : F)).comp
        (ContinuousLinearMap.snd ℝ E F))) (b, d) =
      (b + s₁ b • (y.1 : E), d + s₂ d • (y.2 : F)) := by
    simp
  exact this.symm.trans h2

/-- **Right inverse on the constraint set.** -/
theorem productLift_ambientToBundle {w : (E × E) × (F × F)}
    (hw₁ : CompactProduct.OnSphere w.1) (hw₂ : CompactProduct.OnSphere w.2) :
    productLift (n := n) (m := m) o₁ o₂ (ambientToBundle o₁ o₂ w) = w := by
  let q : sphere (0 : E) 1 := ⟨w.1.1, by simpa using hw₁.1⟩
  let k : sphere (0 : F) 1 := ⟨w.2.1, by simpa using hw₂.1⟩
  have hq : radial o₁ w.1.1 = q := radial_sphere o₁ q
  have hk : radial o₂ w.2.1 = k := radial_sphere o₂ k
  have hz : ambientToBundle (n := n) (m := m) o₁ o₂ w =
      PhaseLift.coLift (ProdModel n m) incl ((q, k), pairing w) := by
    simp only [ambientToBundle, hq, hk]
  have o₁' : ⟪w.1.2, (q : E)⟫_ℝ = 0 := (real_inner_comm _ _).trans hw₁.2
  have o₂' : ⟪w.2.2, (k : F)⟫_ℝ = 0 := (real_inner_comm _ _).trans hw₂.2
  have key₁ : riesz E ((momentum o₁ o₂ (PhaseLift.coLift (ProdModel n m) incl ((q, k), pairing w))).comp
      (ContinuousLinearMap.inl ℝ E F)) = w.1.2 := by
    apply ext_inner_right ℝ
    intro b
    rw [inner_riesz]
    obtain ⟨c₁, c₂, hc⟩ := dIncl_mfderiv_retr (n := n) (m := m) o₁ o₂ (q, k) b 0
    change pairing w (dIncl (q, k)
      (mfderiv 𝓘(ℝ, E × F) (ProdModel n m) (retr o₁ o₂) (incl (q, k)) (b, 0))) = _
    rw [hc, pairing_apply]
    simp [inner_add_right, real_inner_smul_right, o₁', o₂']
  have key₂ : riesz F ((momentum o₁ o₂ (PhaseLift.coLift (ProdModel n m) incl ((q, k), pairing w))).comp
      (ContinuousLinearMap.inr ℝ E F)) = w.2.2 := by
    apply ext_inner_right ℝ
    intro d
    rw [inner_riesz]
    obtain ⟨c₁, c₂, hc⟩ := dIncl_mfderiv_retr (n := n) (m := m) o₁ o₂ (q, k) 0 d
    change pairing w (dIncl (q, k)
      (mfderiv 𝓘(ℝ, E × F) (ProdModel n m) (retr o₁ o₂) (incl (q, k)) (0, d))) = _
    rw [hc, pairing_apply]
    simp [inner_add_right, real_inner_smul_right, o₁', o₂']
  rw [hz]
  change (((q : E), projOrth (q : E) _), ((k : F), projOrth (k : F) _)) = w
  rw [key₁, key₂, projOrth_of_orth hw₁.2, projOrth_of_orth hw₂.2]

/-- **Range of the identification**: exactly the product of the sphere phase sets. -/
theorem range_productLift :
    Set.range (productLift (n := n) (m := m) o₁ o₂) =
      {w | CompactProduct.OnSphere w.1 ∧ CompactProduct.OnSphere w.2} := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    exact productLift_mem o₁ o₂ z
  · intro hw
    exact ⟨_, productLift_ambientToBundle o₁ o₂ hw.1 hw.2⟩

/-- **Compact sets of the constraint set pull back to compact sets.** -/
theorem isCompact_preimage_productLift {K : Set ((E × E) × (F × F))} (hK : IsCompact K)
    (hsub : K ⊆ {w | CompactProduct.OnSphere w.1 ∧ CompactProduct.OnSphere w.2}) :
    IsCompact (productLift (n := n) (m := m) o₁ o₂ ⁻¹' K) := by
  have himage : productLift (n := n) (m := m) o₁ o₂ ⁻¹' K =
      ambientToBundle (n := n) (m := m) o₁ o₂ '' K := by
    ext z
    constructor
    · intro hz
      exact ⟨_, hz, ambientToBundle_productLift o₁ o₂ z⟩
    · rintro ⟨w, hw, rfl⟩
      change productLift o₁ o₂ (ambientToBundle o₁ o₂ w) ∈ K
      rw [productLift_ambientToBundle o₁ o₂ (hsub hw).1 (hsub hw).2]
      exact hw
  rw [himage]
  refine hK.image_of_continuousOn fun w hw => ?_
  have h₁ : w.1.1 ≠ 0 := by
    intro h; have := (hsub hw).1.1; rw [h, norm_zero] at this; exact zero_ne_one this
  have h₂ : w.2.1 ≠ 0 := by
    intro h; have := (hsub hw).2.1; rw [h, norm_zero] at this; exact zero_ne_one this
  exact (contMDiffAt_ambientToBundle o₁ o₂ h₁ h₂).continuousAt.continuousWithinAt

end Inverse

/-! ## Naturality of the symplectic form -/

section Omega

variable (o₁ : sphere (0 : E) 1) (o₂ : sphere (0 : F) 1)

omit [Fact (Module.finrank ℝ E = n + 1)] [Fact (Module.finrank ℝ F = m + 1)] in
/-- `pairing` as a continuous linear map. -/
def pairingL : (E × E) × (F × F) →L[ℝ] (E × F →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := pairing
      map_add' := fun a b => by
        apply ContinuousLinearMap.ext; intro v
        simp only [pairing_apply, Prod.fst_add, Prod.snd_add, inner_add_left,
          ContinuousLinearMap.add_apply]
        ring
      map_smul' := fun c a => by
        apply ContinuousLinearMap.ext; intro v
        simp only [pairing_apply, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
          RingHom.id_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring }

omit [Fact (Module.finrank ℝ E = n + 1)] [Fact (Module.finrank ℝ F = m + 1)] in
theorem pairingL_apply (w : (E × E) × (F × F)) : pairingL w = pairing w := rfl

omit [Fact (Module.finrank ℝ E = n + 1)] [Fact (Module.finrank ℝ F = m + 1)] in
/-- The linear map from the ambient model to cotangent coordinates of `E × F`. -/
def linPhase : (E × E) × (F × F) →L[ℝ] Phase (E × F) :=
  ((ContinuousLinearMap.fst ℝ E E).prodMap (ContinuousLinearMap.fst ℝ F F)).prod pairingL

omit [Fact (Module.finrank ℝ E = n + 1)] [Fact (Module.finrank ℝ F = m + 1)] in
/-- The canonical form of `E × F` pulls back along `linPhase` to the constrained ambient form. -/
theorem omega_linPhase (v w : (E × E) × (F × F)) :
    omega (linPhase v) (linPhase w) =
      CompactProduct.ambientOmega v.1 w.1 + CompactProduct.ambientOmega v.2 w.2 := by
  change pairing w (v.1.1, v.2.1) - pairing v (w.1.1, w.2.1) = _
  simp only [pairing_apply, CompactProduct.ambientOmega, omega_apply, innerSL_apply_apply]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- **Naturality of the symplectic form for the product identification.** In every
standard cotangent chart of `T*(Sⁿ × Sᵐ)`, the derivative of `productLift` carries the
canonical form `ω` to the constrained ambient form of `CompactProduct`. -/
theorem omega_productLift_chart (a : ProductCotangent E F n m) {x : Phase (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hx : x ∈ (extChartAt (BundleModel (ProdModel n m)) a).target)
    (u w : Phase (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    CompactProduct.ambientOmega
        (fderiv ℝ (productLift o₁ o₂ ∘ (extChartAt (BundleModel (ProdModel n m)) a).symm) x u).1
        (fderiv ℝ (productLift o₁ o₂ ∘ (extChartAt (BundleModel (ProdModel n m)) a).symm) x w).1 +
      CompactProduct.ambientOmega
        (fderiv ℝ (productLift o₁ o₂ ∘ (extChartAt (BundleModel (ProdModel n m)) a).symm) x u).2
        (fderiv ℝ (productLift o₁ o₂ ∘ (extChartAt (BundleModel (ProdModel n m)) a).symm) x w).2 =
      omega u w := by
  set c := extChartAt (BundleModel (ProdModel n m)) a
  let Φ : ProductCotangent E F n m → Phase (E × F) := fun z => linPhase (productLift o₁ o₂ z)
  have hΦ : ContMDiff (BundleModel (ProdModel n m)) 𝓘(ℝ, Phase (E × F)) ∞ Φ :=
    linPhase.contDiff.contMDiff.comp (contMDiff_productLift o₁ o₂)
  have hθ : ∀ z, (theta (Φ z)).comp (mfderiv (BundleModel (ProdModel n m)) 𝓘(ℝ, Phase (E × F)) Φ z) =
      tautological (ProdModel n m) z := by
    intro z
    have h := PhaseLift.theta_liftPhase (ι := incl)
      (p := fun z => pairing (productLift o₁ o₂ z)) z
      ((contMDiff_incl (n := n) (m := m) z.1).mdifferentiableAt (by simp))
      (pairing_productLift_comp o₁ o₂ z) ((hΦ z).mdifferentiableAt (by simp))
    exact h
  have hω := PhaseLift.omega_chart_of_theta
    (hΦ.of_le (WithTop.coe_le_coe.mpr le_top)) hθ a hx u w
  have hd : DifferentiableAt ℝ (productLift o₁ o₂ ∘ c.symm) x :=
    (contMDiffAt_iff_contDiffAt.mp ((contMDiff_productLift o₁ o₂ _).comp x
      (SymplecticChart.contMDiffAt_chart_symm (ProdModel n m) a hx))).differentiableAt (by simp)
  have hcomp : fderiv ℝ (Φ ∘ c.symm) x = linPhase.comp (fderiv ℝ (productLift o₁ o₂ ∘ c.symm) x) :=
    ((linPhase (E := E) (F := F)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [hcomp] at hω
  simp only [ContinuousLinearMap.comp_apply] at hω
  rw [omega_linPhase] at hω
  exact hω

end Omega

end Taghavi.ProductLift
