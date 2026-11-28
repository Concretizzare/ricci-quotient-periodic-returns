module

public import Taghavi.TaghaviTarget
public import Taghavi.EinsteinVectors
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Covering.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # A formal route to `NoEinsteinMetric (ProdModel 2 1) S2S1`, and what it still needs

Proved here, with no new axioms:

1. **Explicit covering** `cover : S² × ℝ → S² × S¹`, `(p, t) ↦ (p, (cos t, sin t))`
   (`isCoveringMap_cover`), through Mathlib's `Circle.isCoveringMap_exp` and a product lemma
   `isCoveringMap_prodMap_id` (absent from Mathlib).
2. `S² × ℝ` is connected and **not compact** (`not_compactSpace_sphere_prod_real`).
3. **Ends obstruction**: for compact nonempty `S`, `S × ℝ` is **not homeomorphic** to a real normed
   space of dimension `≥ 2` (`compact_prod_real_not_homeomorph`). Elementary: in `V` every compact set
   lies in a compact set with preconnected complement; in `S × ℝ` the slice `S × {0}` does not.
4. `S × ℝ` is simply connected when `S` is (`simplyConnected_prod_real`).
5. **Reduction** (`noEinsteinMetric_of_gaps`): `NoEinsteinMetric (ProdModel 2 1) S2S1` follows from
   * `MyersCoverStatement`: on a compact boundaryless 3-manifold, constant curvature `κ > 0` makes
     every connected covering space compact (Bonnet–Myers for the lifted complete metric);
   * `CartanHadamardCoverStatement`: on a compact boundaryless 3-manifold, constant curvature
     `κ ≤ 0` makes every simply connected covering space homeomorphic to the model space `E`
     (Cartan–Hadamard for the lifted complete metric);
   * `SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)`.

   The three are **hypotheses**, stated for general manifolds (not only `S² × S¹`), so they are
   instances of the classical theorems and not vacuous restatements of the goal. None is proved here,
   and none is in Mathlib at commit `fc4f59e5`.
-/

@[expose] public section
noncomputable section

namespace Taghavi.NoEinsteinRoute
open Set Metric Bundle TaghaviTarget ProductLift ProductTransfer
open scoped Manifold ContDiff Topology

/-! ## 1. Covering maps -/

/-- The product of the identity with a covering map is a covering map. -/
theorem isCoveringMap_prodMap_id {S E X : Type*} [TopologicalSpace S] [TopologicalSpace E]
    [TopologicalSpace X] {f : E → X} (hf : IsCoveringMap f) :
    IsCoveringMap (Prod.map (id : S → S) f) := by
  rintro ⟨s, x⟩
  obtain ⟨hI, U, hxU, hU, hfU, H, hH⟩ := hf x
  have c1 : Continuous fun p : ↥(Prod.map (id : S → S) f ⁻¹' (univ ×ˢ U)) =>
      (⟨p.1.2, p.2.2⟩ : ↥(f ⁻¹' U)) :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have c2 : Continuous fun q : ↥((univ : Set S) ×ˢ U) × (f ⁻¹' {x}) =>
      ((⟨q.1.1.2, q.1.2.2⟩ : ↥U), q.2) :=
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      continuous_snd
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := f ⁻¹' {x})
    ⟨hI, univ ×ˢ U, ⟨trivial, hxU⟩, isOpen_univ.prod hU, isOpen_univ.prod hfU,
      { toFun := fun p => (⟨(p.1.1, (H ⟨p.1.2, p.2.2⟩).1.1), ⟨trivial, (H ⟨p.1.2, p.2.2⟩).1.2⟩⟩,
          (H ⟨p.1.2, p.2.2⟩).2)
        invFun := fun q => ⟨(q.1.1.1, (H.symm (⟨q.1.1.2, q.1.2.2⟩, q.2)).1),
          ⟨trivial, (H.symm (⟨q.1.1.2, q.1.2.2⟩, q.2)).2⟩⟩
        left_inv := fun p => by
          refine Subtype.ext (Prod.ext rfl ?_)
          change (H.symm (H ⟨p.1.2, p.2.2⟩)).1 = p.1.2
          rw [H.symm_apply_apply]
        right_inv := fun q => by
          have h := H.apply_symm_apply (⟨q.1.1.2, q.1.2.2⟩, q.2)
          refine Prod.ext (Subtype.ext (Prod.ext rfl (congrArg (fun r => r.1.1) h))) ?_
          change (H (H.symm (⟨q.1.1.2, q.1.2.2⟩, q.2))).2 = q.2
          rw [h]
        continuous_toFun :=
          (((continuous_fst.comp continuous_subtype_val).prodMk
            (continuous_subtype_val.comp (continuous_fst.comp (H.continuous.comp c1)))).subtype_mk
              _).prodMk (continuous_snd.comp (H.continuous.comp c1))
        continuous_invFun :=
          ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
            (continuous_subtype_val.comp (H.symm.continuous.comp c2))).subtype_mk _ },
      fun p => Prod.ext rfl (hH _)⟩

/-- The unit circle of `ℂ` and the unit circle of `ℝ²` are homeomorphic. -/
def circleToSphere : Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr z, by simp⟩
  invFun w := ⟨Complex.orthonormalBasisOneI.repr.symm w, mem_sphere_zero_iff_norm.mpr
    (by rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp w.2)⟩
  left_inv z := Circle.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply z)
  right_inv w := Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply w.1)
  continuous_toFun :=
    (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).subtype_mk
      fun z => by simpa using mem_sphere_zero_iff_norm.mp z.2
  continuous_invFun :=
    (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val).subtype_mk
      fun w => mem_sphere_zero_iff_norm.mpr
        (by rw [Function.comp_apply, LinearIsometryEquiv.norm_map]
            exact mem_sphere_zero_iff_norm.mp w.2)

/-- `S²`. -/
abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The angle map `ℝ → S¹ ⊆ ℝ²`, `t ↦ (cos t, sin t)`. -/
def angle : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := circleToSphere ∘ Circle.exp

theorem isCoveringMap_angle : IsCoveringMap angle :=
  Circle.isCoveringMap_exp.homeomorph_comp circleToSphere

/-- **The explicit covering `S² × ℝ → S² × S¹`.** -/
def cover : S2 × ℝ → S2S1 := Prod.map id angle

theorem isCoveringMap_cover : IsCoveringMap cover :=
  isCoveringMap_prodMap_id isCoveringMap_angle

/-! ## 2. Elementary topology of `S² × ℝ` -/

theorem rank_three : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

instance : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩

instance : ConnectedSpace S2 :=
  isConnected_iff_connectedSpace.mp (isConnected_sphere rank_three 0 zero_le_one)

example : ConnectedSpace (S2 × ℝ) := inferInstance

theorem not_compactSpace_sphere_prod_real : ¬ CompactSpace (S2 × ℝ) := by
  intro h
  have hc := (isCompact_univ (X := S2 × ℝ)).image continuous_snd
  rw [image_univ_of_surjective (fun t => ⟨(Classical.arbitrary S2, t), rfl⟩)] at hc
  exact noncompact_univ ℝ hc

/-- `S × ℝ` deformation retracts onto `S`. -/
def prodRealHomotopyEquiv (S : Type*) [TopologicalSpace S] :
    ContinuousMap.HomotopyEquiv (S × ℝ) S where
  toFun := ⟨Prod.fst, continuous_fst⟩
  invFun := ⟨fun s => (s, 0), by fun_prop⟩
  left_inv := ⟨{ toFun := fun p => (p.2.1, (p.1 : ℝ) * p.2.2)
                 continuous_toFun := by fun_prop
                 map_zero_left := fun _ => by simp
                 map_one_left := fun _ => by simp }⟩
  right_inv := ContinuousMap.Homotopic.refl _

theorem simplyConnected_prod_real {S : Type*} [TopologicalSpace S] [SimplyConnectedSpace S] :
    SimplyConnectedSpace (S × ℝ) :=
  (prodRealHomotopyEquiv S).simplyConnectedSpace

/-! ## 3. Ends: `S × ℝ` is not homeomorphic to a normed space of dimension `≥ 2` -/

theorem isPreconnected_compl_closedBall {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : 1 < Module.rank ℝ V) {R : ℝ} (hR : 0 ≤ R) : IsPreconnected (closedBall (0 : V) R)ᶜ := by
  have eq : (closedBall (0 : V) R)ᶜ = (fun p : V × ℝ => p.2 • p.1) '' (sphere 0 1 ×ˢ Ioi R) := by
    ext y
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le, mem_image, mem_prod,
      mem_sphere_iff_norm, sub_zero, mem_Ioi, Prod.exists]
    constructor
    · intro hy
      have hy0 : ‖y‖ ≠ 0 := (hR.trans_lt hy).ne'
      refine ⟨‖y‖⁻¹ • y, ‖y‖, ⟨?_, hy⟩, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0]
      · rw [smul_smul, mul_inv_cancel₀ hy0, one_smul]
    · rintro ⟨v, t, ⟨hv, ht⟩, rfl⟩
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos (hR.trans_lt ht)]
      exact ht
  rw [eq]
  exact ((isConnected_sphere h 0 zero_le_one).isPreconnected.prod isPreconnected_Ioi).image _
    (by fun_prop : Continuous fun p : V × ℝ => p.2 • p.1).continuousOn

/-- In `S × ℝ`, no compact set containing `S × {0}` has a preconnected complement. -/
theorem not_isPreconnected_compl {S : Type*} [TopologicalSpace S] [Nonempty S] {L : Set (S × ℝ)}
    (hL : IsCompact L) (hK : (univ : Set S) ×ˢ ({0} : Set ℝ) ⊆ L) : ¬ IsPreconnected Lᶜ := by
  intro hc
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hL.image continuous_snd).isBounded
  let o := Classical.arbitrary S
  have hC0 : 0 ≤ C := by
    simpa using hC 0 ⟨(o, 0), hK ⟨trivial, rfl⟩, rfl⟩
  have out : ∀ t : ℝ, C < |t| → (o, t) ∈ Lᶜ := fun t ht hmem =>
    absurd (hC t ⟨(o, t), hmem, rfl⟩) (by rw [Real.norm_eq_abs]; exact not_le.mpr ht)
  have h1 : C + 1 ∈ Prod.snd '' Lᶜ :=
    ⟨_, out (C + 1) (by rw [abs_of_pos (by linarith)]; linarith), rfl⟩
  have h2 : -(C + 1) ∈ Prod.snd '' Lᶜ :=
    ⟨_, out (-(C + 1)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith), rfl⟩
  obtain ⟨z, hz, hz0⟩ := (hc.image _ continuous_snd.continuousOn).Icc_subset h2 h1
    (show (0 : ℝ) ∈ Icc (-(C + 1)) (C + 1) from ⟨by linarith, by linarith⟩)
  exact hz (hK ⟨trivial, hz0⟩)

/-- **Ends obstruction.** For compact nonempty `S`, `S × ℝ` is not homeomorphic to a real normed
space of dimension at least two. -/
theorem compact_prod_real_not_homeomorph {S V : Type*} [TopologicalSpace S] [CompactSpace S]
    [Nonempty S] [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    (h : 1 < Module.rank ℝ V) : IsEmpty ((S × ℝ) ≃ₜ V) := by
  refine ⟨fun φ => ?_⟩
  let K : Set (S × ℝ) := (univ : Set S) ×ˢ ({0} : Set ℝ)
  have hK : IsCompact K := isCompact_univ.prod isCompact_singleton
  obtain ⟨r, hr⟩ := (hK.image φ.continuous).isBounded.subset_closedBall (0 : V)
  let L := φ ⁻¹' closedBall (0 : V) (max r 0)
  have hL : IsCompact L := φ.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hKL : K ⊆ L := fun z hz =>
    closedBall_subset_closedBall (le_max_left r 0) (hr (mem_image_of_mem φ hz))
  have hc : IsPreconnected Lᶜ := by
    have e : Lᶜ = φ.symm '' (closedBall (0 : V) (max r 0))ᶜ := by
      rw [φ.image_symm, preimage_compl]
    rw [e]
    exact (isPreconnected_compl_closedBall h (le_max_right r 0)).image _
      φ.symm.continuous.continuousOn
  exact not_isPreconnected_compl hL hKL hc

/-! ## 4. The two classical theorems, as explicit hypotheses for general manifolds -/

/-- **Bonnet–Myers, covering form (not proved here).** On a compact boundaryless 3-manifold, a
smooth metric of constant curvature `κ > 0` makes every connected covering space compact. -/
def MyersCoverStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M], Module.finrank ℝ E = 3 →
    ∀ (_ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)) (κ : ℝ), 0 < κ →
      EinsteinVectors.HasConstantCurvature I (M := M) κ →
      ∀ (X : Type) [TopologicalSpace X] [ConnectedSpace X] (p : X → M), IsCoveringMap p →
        CompactSpace X

/-- **Cartan–Hadamard, covering form (not proved here).** On a compact boundaryless 3-manifold, a
smooth metric of constant curvature `κ ≤ 0` makes every simply connected covering space
homeomorphic to the model space. -/
def CartanHadamardCoverStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M], Module.finrank ℝ E = 3 →
    ∀ (_ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)) (κ : ℝ), κ ≤ 0 →
      EinsteinVectors.HasConstantCurvature I (M := M) κ →
      ∀ (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] (p : X → M), IsCoveringMap p →
        Nonempty (X ≃ₜ E)

/-- `π₁(S²) = 1` (not proved here; absent from Mathlib). -/
def SphereSimplyConnected : Prop := SimplyConnectedSpace S2

theorem finrank_model : Module.finrank ℝ (Model 2 1) = 3 := by simp

/-- **Reduction.** The two classical theorems and `π₁(S²) = 1` imply that `S² × S¹` carries no
Einstein metric. Uses the multilinear constant-curvature theorem, the explicit covering and the
ends obstruction, all proved above. -/
theorem noEinsteinMetric_of_gaps (hM : MyersCoverStatement) (hC : CartanHadamardCoverStatement)
    (hπ : SphereSimplyConnected) : NoEinsteinMetric (ProdModel 2 1) S2S1 := by
  intro g hg hE
  obtain ⟨c, hc⟩ := hE
  have hκ := EinsteinVectors.hasConstantCurvature_of_einstein (ProdModel 2 1) (M := S2S1)
    finrank_model c hc
  rcases lt_or_ge 0 (c / 2) with hpos | hneg
  · exact not_compactSpace_sphere_prod_real
      (hM (Model 2 1) _ (ProdModel 2 1) S2S1 finrank_model g hg (c / 2) hpos hκ _ cover
        isCoveringMap_cover)
  · haveI : SimplyConnectedSpace S2 := hπ
    haveI := simplyConnected_prod_real (S := S2)
    obtain ⟨φ⟩ := hC (Model 2 1) _ (ProdModel 2 1) S2S1 finrank_model g hg (c / 2) hneg hκ _ cover
      isCoveringMap_cover
    have hrank : 1 < Module.rank ℝ (Model 2 1) := by
      rw [← Module.finrank_eq_rank, finrank_model]
      norm_num
    exact (compact_prod_real_not_homeomorph (S := S2) hrank).false φ

end Taghavi.NoEinsteinRoute
