module

public import Taghavi.Periodic
public import Taghavi.RicciRigidity
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.Structures

/-! Transport of the Rayleigh Hamiltonian by the Riemannian musical maps. -/

@[expose] public section
noncomputable section

namespace Taghavi.Musical
open Bundle Cotangent InnerProductSpace
open scoped Manifold Bundle Topology ContDiff

variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
  (I : ModelWithCorners ℝ E K) [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold I 1 M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- Lower an index with the Riemannian metric at the base point. -/
def flat (p : TangentBundle I M) : BundleSpace I M :=
  ⟨p.1, toDual ℝ (TangentSpace I p.1) p.2⟩

/-- Raise an index by the inverse of the fiberwise Riesz isometry. -/
def sharp (p : BundleSpace I M) : TangentBundle I M :=
  ⟨p.1, (toDual ℝ (TangentSpace I p.1)).symm p.2⟩

@[simp] theorem sharp_flat (p : TangentBundle I M) : sharp I (flat I p) = p := by
  rcases p with ⟨x,v⟩
  exact congrArg (TotalSpace.mk x) ((toDual ℝ (TangentSpace I x)).symm_apply_apply v)

@[simp] theorem flat_sharp (p : BundleSpace I M) : flat I (sharp I p) = p := by
  rcases p with ⟨x,a⟩
  exact congrArg (TotalSpace.mk x) ((toDual ℝ (TangentSpace I x)).apply_symm_apply a)

@[simp] theorem flat_ne_zero (p : TangentBundle I M) : (flat I p).2 ≠ 0 ↔ p.2 ≠ 0 := by
  exact (map_eq_zero_iff _ (toDual ℝ (TangentSpace I p.1)).injective).not

@[simp] theorem sharp_ne_zero (p : BundleSpace I M) : (sharp I p).2 ≠ 0 ↔ p.2 ≠ 0 := by
  exact (map_eq_zero_iff _ (toDual ℝ (TangentSpace I p.1)).symm.injective).not

section Homeomorphism
open ContinuousLinearMap Filter

/-- The metric Riesz isomorphism, regarded as a continuous linear equivalence. -/
abbrev riesz (x : M) : TangentSpace I x ≃L[ℝ] Fiber I x :=
  (toDual ℝ (TangentSpace I x)).toContinuousLinearEquiv

variable {n : WithTop ℕ∞}

theorem contMDiff_riesz [IsContMDiffRiemannianBundle I n E (fun x : M => TangentSpace I x)] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        (E := fun x => TangentSpace I x →L[ℝ] Fiber I x) (riesz I x).toContinuousLinearMap) := by
  obtain ⟨g,hg,he⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
    (IB := I) (n := n) (F := E) (E := fun x : M => TangentSpace I x)
  have eq (x : M) : (riesz I x).toContinuousLinearMap = g x := by
    ext v w
    exact he x v w
  simpa only [eq] using hg

/-- In local bundle coordinates, raising an index inverts the metric matrix.
Operator inversion is smooth at each invertible metric. -/
theorem contMDiff_riesz_symm [IsContMDiffRiemannianBundle I n E (fun x : M => TangentSpace I x)] :
    ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E)) n
      (fun x : M => TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E) x
        (E := fun x => Fiber I x →L[ℝ] TangentSpace I x) (riesz I x).symm.toContinuousLinearMap) := by
  let T := (TangentSpace I : M → Type _)
  let D := (Fiber I : M → Type _)
  let F := E →L[ℝ] ℝ
  intro a
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let b x := inCoordinates E T F D a x a x (riesz I x).toContinuousLinearMap
  have hb : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) n b a :=
    ((contMDiffAt_hom_bundle (IM := I) (IB := I) (E₁ := T) (E₂ := D)
      (F₁ := E) (F₂ := F) _).1 (contMDiff_riesz (M := M) I a)).2
  have ht : a ∈ (trivializationAt E T a).baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hd : a ∈ (trivializationAt F D a).baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have inv : (b a).IsInvertible := by
    unfold b
    rw [inCoordinates_eq ht hd]
    exact isInvertible_equiv.comp (isInvertible_equiv.comp isInvertible_equiv)
  apply ((inv.contDiffAt_map_inverse (n := n)).contMDiffAt.comp a hb).congr_of_eventuallyEq
  filter_upwards [(trivializationAt E T a).open_baseSet.mem_nhds ht,
    (trivializationAt F D a).open_baseSet.mem_nhds hd] with x hT hD
  change inCoordinates F D E T a x a x (riesz I x).symm.toContinuousLinearMap =
    (inCoordinates E T F D a x a x (riesz I x).toContinuousLinearMap).inverse
  rw [inCoordinates_eq hD hT, inCoordinates_eq hT hD]
  simp only [inverse_equiv_comp, inverse_comp_equiv, ContinuousLinearEquiv.symm_symm, inverse_equiv]
  rfl

theorem contMDiff_flat [IsContMDiffRiemannianBundle I n E (fun x : M => TangentSpace I x)] :
    ContMDiff (I.prod 𝓘(ℝ, E)) (BundleModel I) n (flat (M := M) I) := by
  apply ContMDiff.clm_bundle_apply (F₁ := E) (F₂ := E →L[ℝ] ℝ)
    (E₁ := TangentSpace I) (E₂ := Fiber I)
    (ϕ := fun p : TangentBundle I M => (riesz I p.1).toContinuousLinearMap)
  · exact (contMDiff_riesz I).comp (Bundle.contMDiff_proj (TangentSpace I : M → Type _))
  · exact contMDiff_id

theorem contMDiff_sharp [IsContMDiffRiemannianBundle I n E (fun x : M => TangentSpace I x)] :
    ContMDiff (BundleModel I) (I.prod 𝓘(ℝ, E)) n (sharp (M := M) I) := by
  apply ContMDiff.clm_bundle_apply (F₁ := E →L[ℝ] ℝ) (F₂ := E)
    (E₁ := Fiber I) (E₂ := TangentSpace I)
    (ϕ := fun p : BundleSpace I M => (riesz I p.1).symm.toContinuousLinearMap)
  · exact (contMDiff_riesz_symm I).comp (Bundle.contMDiff_proj (Fiber I : M → Type _))
  · exact contMDiff_id

variable [IsContMDiffRiemannianBundle I 0 E (fun x : M => TangentSpace I x)]

theorem continuous_flat : Continuous (flat (M := M) I) :=
  (contMDiff_flat (n := 0) I).continuous

theorem continuous_sharp : Continuous (sharp (M := M) I) :=
  (contMDiff_sharp (n := 0) I).continuous

/-- The metric identifies the tangent and cotangent total spaces homeomorphically. -/
def homeomorph : TangentBundle I M ≃ₜ BundleSpace I M where
  toFun := flat I
  invFun := sharp I
  left_inv := sharp_flat I
  right_inv := flat_sharp I
  continuous_toFun := continuous_flat I
  continuous_invFun := continuous_sharp I

end Homeomorphism

/-- The Hamiltonian defined by evaluating the tensor on the metric dual of a covector. -/
def hamiltonian (A : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x))
    (p : BundleSpace I M) : ℝ :=
  let v := (sharp I p).2
  A p.1 v v / ‖v‖^2

@[simp] theorem hamiltonian_flat (A : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x))
    (p : TangentBundle I M) :
    hamiltonian I A (flat I p) = A p.1 p.2 p.2 / ‖p.2‖^2 := by
  unfold hamiltonian
  dsimp only
  rw [show (sharp I (flat I p)).2 = p.2 from (toDual ℝ (TangentSpace I p.1)).symm_apply_apply p.2]
  rfl

/-- The value of the quotient depends only on the line spanned by a covector. -/
theorem hamiltonian_smul (A : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x))
    (p : BundleSpace I M) {s : ℝ} (hs : s ≠ 0) :
    hamiltonian I A ⟨p.1, s • p.2⟩ = hamiltonian I A p := by
  let v : TangentSpace I p.1 := (riesz I p.1).symm p.2
  change A p.1 ((riesz I p.1).symm (s • p.2)) ((riesz I p.1).symm (s • p.2)) /
      ‖(riesz I p.1).symm (s • p.2)‖^2 = A p.1 v v / ‖v‖^2
  rw [map_smul]
  change A p.1 (s • v) (s • v) / ‖s • v‖^2 = _
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  rw [← mul_assoc, ← sq, mul_div_mul_left _ _ (pow_ne_zero 2 hs)]

/-- A bilinear tensor with regularity `n` gives a Rayleigh Hamiltonian of the same
regularity away from the zero covectors. -/
theorem contMDiffAt_hamiltonian {n : WithTop ℕ∞}
    [IsContMDiffRiemannianBundle I n E (fun x : M => TangentSpace I x)]
    (A : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x))
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        (E := fun x => TangentSpace I x →L[ℝ] Fiber I x) (A x).toContinuousBilinearMap))
    (p : BundleSpace I M) (hp : p.2 ≠ 0) :
    ContMDiffAt (BundleModel I) 𝓘(ℝ, ℝ) n (hamiltonian I A) p := by
  let v (q : BundleSpace I M) := (sharp I q).2
  have hv := contMDiff_sharp (M := M) (n := n) I
  have ha : ContMDiffAt (BundleModel I) (I.prod 𝓘(ℝ, ℝ)) n
      (fun q : BundleSpace I M => TotalSpace.mk' ℝ q.1 (E := Bundle.Trivial M ℝ)
        (A q.1 (v q) (v q))) p := by
    apply ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
      (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := Bundle.Trivial M ℝ)
      (ψ := fun q : BundleSpace I M => (A q.1).toContinuousBilinearMap)
    · exact (hA.comp (Bundle.contMDiff_proj (Fiber I : M → Type _))).contMDiffAt
    · exact hv.contMDiffAt
    · exact hv.contMDiffAt
  have hnum : ContMDiffAt (BundleModel I) 𝓘(ℝ, ℝ) n
      (fun q : BundleSpace I M => A q.1 (v q) (v q)) p :=
    (contMDiffAt_totalSpace.mp ha).2
  have hden : ContMDiffAt (BundleModel I) 𝓘(ℝ, ℝ) n
      (fun q : BundleSpace I M => inner ℝ (v q) (v q)) p :=
    ContMDiffAt.inner_bundle (F := E) (E := TangentSpace I) hv.contMDiffAt hv.contMDiffAt
  have eq : hamiltonian I A = (fun q : BundleSpace I M => A q.1 (v q) (v q)) /
      (fun q => inner ℝ (v q) (v q)) := by
    funext q
    rw [Pi.div_apply,real_inner_self_eq_norm_sq]
    rfl
  rw [eq]
  exact hnum.div₀ hden (real_inner_self_pos.mpr ((sharp_ne_zero I p).2 hp)).ne'

abbrev PuncturedTangent := {z : TangentBundle I M // z.2 ≠ 0}
abbrev PuncturedCotangent := {z : BundleSpace I M // z.2 ≠ 0}

def puncturedFlat (v : PuncturedTangent (M := M) I) : PuncturedCotangent (M := M) I :=
  ⟨flat I v.val, (flat_ne_zero I v.val).2 v.property⟩

theorem continuous_puncturedFlat
    [IsContMDiffRiemannianBundle I 0 E (fun x : M => TangentSpace I x)] :
    Continuous (puncturedFlat (M := M) I) :=
  ((continuous_flat (M := M) I).comp continuous_subtype_val).subtype_mk _

/-- The musical homeomorphism restricts to the complements of the two zero sections. -/
def puncturedHomeomorph [IsContMDiffRiemannianBundle I 0 E (fun x : M => TangentSpace I x)] :
    PuncturedTangent (M := M) I ≃ₜ PuncturedCotangent (M := M) I :=
  (homeomorph I).subtype fun p => (flat_ne_zero I p).symm

theorem locallyConstant_transport
    [IsContMDiffRiemannianBundle I 0 E (fun x : M => TangentSpace I x)]
    (A : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x)) :
    IsLocallyConstant (fun p : PuncturedCotangent (M := M) I => hamiltonian I A p.val) ↔
      IsLocallyConstant (fun v : PuncturedTangent (M := M) I =>
        A v.val.1 v.val.2 v.val.2 / ‖v.val.2‖^2) := by
  let e := puncturedHomeomorph (M := M) I
  let H := fun p : PuncturedCotangent (M := M) I => hamiltonian I A p.val
  have he : H ∘ e = (fun v : PuncturedTangent (M := M) I =>
      A v.val.1 v.val.2 v.val.2 / ‖v.val.2‖^2) := funext fun v => hamiltonian_flat I A v.val
  rw [← he]
  constructor
  · exact fun h => h.comp_continuous e.continuous
  · intro h
    have eq : (H ∘ e) ∘ e.symm = H := funext fun p => congrArg H (e.apply_symm_apply p)
    change IsLocallyConstant H
    rw [← eq]
    exact h.comp_continuous e.symm.continuous

theorem locallyConstant_iff_proportional
    [IsContMDiffRiemannianBundle I 0 E (fun x : M => TangentSpace I x)]
    [T2Space (TangentBundle I M)] [PreconnectedSpace M]
    [∀ x : M, Nontrivial (TangentSpace I x)]
    (A : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x)) (hA : ∀ x, (A x).IsSymm) :
    IsLocallyConstant (fun p : {z : BundleSpace I M // z.2 ≠ 0} => hamiltonian I A p) ↔
      ∃ c : ℝ, ∀ x, A x = c • innerₗ (TangentSpace I x) :=
  (locallyConstant_transport I A).trans
    (RicciRigidity.norm_quotient_locally_constant_iff (F := E) A hA)

section Returns

variable [IsManifold I (1+1) M] [I.Boundaryless]
local instance : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
  TangentBundle.contMDiffVectorBundle

/-- Positive returns of the Rayleigh Hamiltonian with local flow regularity and
Liouville transport force the symmetric tensor to be a constant metric multiple. -/
theorem proportional_of_periodic_returns
    [IsContMDiffRiemannianBundle I 0 E (fun x : M => TangentSpace I x)]
    [T2Space (TangentBundle I M)] [PreconnectedSpace M] [∀ x : M, Nontrivial (TangentSpace I x)]
    (A : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x)) (hA : ∀ x, (A x).IsSymm)
    (flow : ℝ → BundleSpace I M → BundleSpace I M) (domain : Set (ℝ × BundleSpace I M))
    (charts : ∀ a : BundleSpace I M, a.2 ≠ 0 →
      Nonempty (ReturnNeighborhood I (hamiltonian I A) flow domain {z | z.2 ≠ 0} a))
    (dH : ∀ y : BundleSpace I M, y.2 ≠ 0 →
      MDifferentiableAt (BundleModel I) 𝓘(ℝ, ℝ) (hamiltonian I A) y)
    (transport : ∀ y : BundleSpace I M, y.2 ≠ 0 → ∀ t : ℝ, 0 < t → (t,y) ∈ domain →
      flow t y = y → FlowPullbackAt I (hamiltonian I A) (flow t) t y)
    (periodic : ∀ y : BundleSpace I M, y.2 ≠ 0 → ∃ t : ℝ, 0 < t ∧ (t,y) ∈ domain ∧ flow t y = y) :
    ∃ c : ℝ, ∀ x, A x = c • innerₗ (TangentSpace I x) :=
  (locallyConstant_iff_proportional I A hA).1
    (locallyConstant_of_periodic_returns I (P := {z | z.2 ≠ 0}) charts dH transport periodic)

end Returns

end Taghavi.Musical
