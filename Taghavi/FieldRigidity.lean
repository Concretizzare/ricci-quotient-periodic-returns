module

public import Taghavi.CanonicalRicci
public import Taghavi.CompleteFlow
public import Taghavi.ReturnExtension

/-! # Ricci rigidity from a Hamiltonian vector field, with no given flow

`metricRicci_rigidity_of_canonical_flow` assumes a flow `φ` with domain `D` and
the structure `IsCanonicalFlow`. Here the flow is constructed. The input is a C²
vector field `v` on the open phase domain whose chart expressions satisfy
`ι_v ω = dH` in every standard cotangent chart (`IsHamiltonianField`). The orbit
hypothesis concerns integral curves of `v`: either `v y = 0` or some integral
curve through `y` returns at a positive time.

Under this hypothesis every trajectory exists for all times (`ReturnExtension`).
`CompleteFlow` then gives a jointly C² flow on the open submanifold. Extended by
the identity off the domain, it is an `IsCanonicalFlow`.
-/

@[expose] public section
noncomputable section
namespace Taghavi.FieldRigidity
open Bundle Set Filter Function TopologicalSpace Cotangent Musical
open scoped Manifold Bundle Topology ContDiff

section Opens

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {U : Opens N}

/-- On the target of the restricted chart, the inverse charts of the open subset
and of the ambient manifold agree. -/
theorem symm_extChartAt_opens (z : U) {y : E'} (hy : y ∈ (extChartAt J z).target) :
    (extChartAt J (z : N)).symm y = ((extChartAt J z).symm y : N) := by
  rw [extChartAt_target] at hy
  simp only [extChartAt_coe_symm, Function.comp_apply]
  exact (chartAt H' (z : N)).subtypeRestr_symm_eqOn ⟨z⟩ hy.1

/-- A map into an open subset is `Cⁿ` once its composite with the inclusion is. -/
theorem contMDiffAt_of_val {E'' H'' X : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {L : ModelWithCorners ℝ E'' H''} [TopologicalSpace X]
    [ChartedSpace H'' X] {n : ℕ∞ω} {f : X → U} {x : X}
    (h : ContMDiffAt L J n (fun y => (f y : N)) x) : ContMDiffAt L J n f x := by
  rw [contMDiffAt_iff_target] at h ⊢
  exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h.1, h.2⟩

/-- Restricting a scalar-valued map to an open subset keeps its manifold derivative. -/
theorem hasMFDerivAt_comp_val {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : N → F} {z : U} {g' : TangentSpace J (z : N) →L[ℝ] F}
    (h : HasMFDerivAt J 𝓘(ℝ, F) g z g') : HasMFDerivAt J 𝓘(ℝ, F) (g ∘ Subtype.val) z g' := by
  refine ⟨h.1.comp continuous_subtype_val.continuousAt, ?_⟩
  have ev : writtenInExtChartAt J 𝓘(ℝ, F) z (g ∘ Subtype.val) =ᶠ[𝓝[range J] (extChartAt J z z)]
      writtenInExtChartAt J 𝓘(ℝ, F) (z : N) g := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := J) z] with y hy
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_apply, id]
    rw [symm_extChartAt_opens z hy]
  exact h.2.congr_of_eventuallyEq ev
    (ev.eq_of_nhdsWithin (extChartAt_target_subset_range (I := J) z (mem_extChartAt_target z)))

end Opens

private theorem totalSpace_t2 {M E : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace E] [T2Space E] {V : M → Type*} [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace E V)] [FiberBundle E V] : T2Space (TotalSpace E V) := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y hne
  by_cases base : x.proj = y.proj
  · let e := trivializationAt E V x.proj
    have hx : x ∈ e.source := e.mem_source.mpr (mem_baseSet_trivializationAt E V x.proj)
    have hy : y ∈ e.source := e.mem_source.mpr (base ▸ (mem_baseSet_trivializationAt E V x.proj))
    have neq : e x ≠ e y := fun h => hne (e.toOpenPartialHomeomorph.injOn hx hy h)
    exact (e.toOpenPartialHomeomorph.continuousAt hx).tendsto.disjoint (disjoint_nhds_nhds.mpr neq)
      (e.toOpenPartialHomeomorph.continuousAt hy).tendsto
  · have proj := FiberBundle.continuous_proj E V
    exact proj.continuousAt.tendsto.disjoint (disjoint_nhds_nhds.mpr base) proj.continuousAt.tendsto

variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
  (I : ModelWithCorners ℝ E K) [TopologicalSpace M] [ChartedSpace K M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-- The intrinsic equation `ι_v ω = dH` on an open phase domain, read in every
standard cotangent chart: the chart image of `v` is `ω`-dual to the chart
differential of `H`. -/
def IsHamiltonianField (P : Opens (BundleSpace I M)) (H : BundleSpace I M → ℝ)
    (v : (z : P) → TangentSpace (BundleModel I) z) : Prop :=
  ∀ (a : BundleSpace I M) (z : P), (z : BundleSpace I M) ∈ (extChartAt (BundleModel I) a).source →
    HasFDerivAt (H ∘ (extChartAt (BundleModel I) a).symm)
      (omega (mfderiv (BundleModel I) 𝓘(ℝ, Phase E) (extChartAt (BundleModel I) a) z (v z)))
      (extChartAt (BundleModel I) a z)

/-- Some integral curve of `v` through `y` returns to `y` at a positive time. -/
def Returns (P : Opens (BundleSpace I M)) (v : (z : P) → TangentSpace (BundleModel I) z)
    (y : P) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ γ : ℝ → P, γ 0 = y ∧ γ T = y ∧ ∀ r ∈ Icc 0 T, IsMIntegralCurveAt γ v r

set_option backward.isDefEq.respectTransparency false in
/-- A C² Hamiltonian vector field whose trajectories are all periodic or
stationary has an actual canonical flow, with the same alternative for every
orbit. Both the flow and its domain are constructed rather than assumed. -/
theorem exists_canonicalFlow (P : Opens (BundleSpace I M)) (H : BundleSpace I M → ℝ)
    (v : (z : P) → TangentSpace (BundleModel I) z)
    (hv : ContMDiff (BundleModel I) (BundleModel I).tangent 2
      (fun z => (⟨z, v z⟩ : TangentBundle (BundleModel I) P)))
    (ham : IsHamiltonianField I P H v)
    (orbits : ∀ y : P, v y = 0 ∨ Returns I P v y) :
    ∃ (D : Set (ℝ × BundleSpace I M)) (φ : ℝ → BundleSpace I M → BundleSpace I M),
      IsCanonicalFlow I P D H φ ∧ ∀ y ∈ (P : Set (BundleSpace I M)),
        (∃ t : ℝ, 0 < t ∧ (t, y) ∈ D ∧ φ t y = y) ∨ (∀ t : ℝ, (t, y) ∈ D → φ t y = y) := by
  classical
  have : T2Space (BundleSpace I M) := totalSpace_t2
  have hv1 : ContMDiff (BundleModel I) (BundleModel I).tangent 1
      (fun z => (⟨z, v z⟩ : TangentBundle (BundleModel I) P)) := hv.of_le (by norm_num)
  have complete : ∀ y : P, ∃ γ : ℝ → P, γ 0 = y ∧ IsMIntegralCurve γ v := by
    intro y
    rcases orbits y with fixed | ⟨T, hT, γ, h0, hTy, hγ⟩
    · exact ⟨fun _ => y, rfl, isMIntegralCurve_const fixed⟩
    · obtain ⟨η, hη0, -, hη⟩ :=
        ReturnExtension.exists_periodic_integral_curve hv1 hT hγ (hTy.trans h0.symm)
      exact ⟨η, hη0.trans h0, hη⟩
  obtain ⟨φ, smooth, zero, add, curve⟩ :=
    CompleteFlow.exists_contMDiff_flow (BundleModel I) (k := 2) (by norm_num) v
      (by exact_mod_cast hv) complete
  have smooth2 : ContMDiff ((𝓘(ℝ, ℝ)).prod (BundleModel I)) (BundleModel I) 2 (uncurry φ) := by
    exact_mod_cast smooth
  let Φ : ℝ → BundleSpace I M → BundleSpace I M :=
    fun t y => if h : y ∈ P then (φ t ⟨y, h⟩ : BundleSpace I M) else y
  let D : Set (ℝ × BundleSpace I M) := {q | q.2 ∈ P}
  have Φ_eq (t : ℝ) (y : P) : Φ t y = φ t y := dif_pos y.2
  have openD : IsOpen D := P.isOpen.preimage continuous_snd
  have jointly (q : ℝ × BundleSpace I M) (hq : q ∈ D) :
      ContMDiffAt ((𝓘(ℝ, ℝ)).prod (BundleModel I)) (BundleModel I) 2
        (fun q : ℝ × BundleSpace I M => Φ q.1 q.2) q := by
    let W : Opens (ℝ × BundleSpace I M) := ⟨D, openD⟩
    let g : W → ℝ × P := fun w => (w.1.1, ⟨w.1.2, w.2⟩)
    have hg : ContMDiff ((𝓘(ℝ, ℝ)).prod (BundleModel I)) ((𝓘(ℝ, ℝ)).prod (BundleModel I)) 2 g := by
      intro w
      refine ContMDiffAt.prodMk (contMDiff_fst.comp contMDiff_subtype_val w) ?_
      exact contMDiffAt_of_val ((contMDiff_snd.comp contMDiff_subtype_val) w)
    have hW : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (BundleModel I)) (BundleModel I) 2
        (fun w : W => Φ (w : ℝ × BundleSpace I M).1 (w : ℝ × BundleSpace I M).2) ⟨q, hq⟩ := by
      refine ((contMDiff_subtype_val.comp (smooth2.comp hg)) ⟨q, hq⟩).congr_of_eventuallyEq
        (Eventually.of_forall fun w => ?_)
      exact dif_pos w.2
    exact (contMDiffAt_subtype_iff (U := W)
      (f := fun q : ℝ × BundleSpace I M => Φ q.1 q.2)).mp hW
  have spatial (t : ℝ) (y : BundleSpace I M) (hP : y ∈ P) :
      ContMDiffAt (BundleModel I) (BundleModel I) 2 (Φ t) y :=
    (jointly (t, y) hP).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  have flow : LocalFlowOn I P D Φ :=
    { open_phase := P.isOpen
      open_domain := openD
      continuous := fun q hq => (jointly q hq).continuousAt.continuousWithinAt
      initial_time := fun _ hy => hy
      initial := fun y hy => by
        change Φ 0 (⟨y, hy⟩ : P) = y
        rw [Φ_eq, zero]
      spatial := fun t y hy => (spatial t y hy).mdifferentiableAt (by norm_num)
      split := by
        intro y hy b _ a _
        let yP : P := ⟨y, hy⟩
        have first : Φ a y = φ a yP := Φ_eq a yP
        refine ⟨hy, ?_, ?_, ?_⟩
        · rw [first]; exact (φ a yP).2
        · change Φ a y ∈ P
          rw [first]; exact (φ a yP).2
        · rw [first, Φ_eq, ← add, sub_add_cancel]
          exact (Φ_eq b yP).symm }
  -- Regularity in the canonical charts
  have chartSmooth (a : BundleSpace I M) (p : ℝ × Phase E)
      (hp : p ∈ chartFlowDomain I D Φ a (chartRegion I P a)) :
      ContDiffAt ℝ 2 (chartFlow I a Φ) p := by
    let c := extChartAt (BundleModel I) a
    have hsymm : ContMDiffAt 𝓘(ℝ, Phase E) (BundleModel I) 2 c.symm p.2 :=
      (contMDiffOn_extChartAt_symm a).contMDiffAt
        ((isOpen_extChartAt_target (I := BundleModel I) a).mem_nhds hp.1.1)
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × Phase E) ((𝓘(ℝ, ℝ)).prod (BundleModel I)) 2
        (fun u : ℝ × Phase E => (u.1, c.symm u.2)) p :=
      ContMDiffAt.prodMk contDiff_fst.contMDiff.contMDiffAt
        (hsymm.comp p contDiff_snd.contMDiff.contMDiffAt)
    have src : Φ p.1 (c.symm p.2) ∈ (chartAt (ModelProd K (E →L[ℝ] ℝ)) a).source := by
      have := hp.2.2.1
      rwa [extChartAt_source] at this
    have h3 : ContMDiffAt (BundleModel I) 𝓘(ℝ, Phase E) 2 c (Φ p.1 (c.symm p.2)) :=
      contMDiffAt_extChartAt' src
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp p ((jointly _ hp.2.1).comp p h1))
  refine ⟨D, Φ, ⟨flow, fun a _ p hp => chartSmooth a p hp, ?_⟩, ?_⟩
  · -- Hamilton's equation for the velocity of the constructed flow
    intro a _ p hp
    let c := extChartAt (BundleModel I) a
    let yP : P := ⟨c.symm p.2, hp.1.2⟩
    let z : P := φ p.1 yP
    have atp : Φ p.1 (c.symm p.2) = z := Φ_eq p.1 yP
    have zsrc : (z : BundleSpace I M) ∈ c.source := atp ▸ hp.2.2.1
    have zchart : (z : BundleSpace I M) ∈ (chartAt (ModelProd K (E →L[ℝ] ℝ)) a).source := by
      rwa [extChartAt_source] at zsrc
    let w : Phase E := v z
    have vel : HasDerivAt (fun s => chartFlow I a Φ (s, p.2))
        (mfderiv (BundleModel I) 𝓘(ℝ, Phase E) c z w) p.1 := by
      have d1 := ((curve yP).isMIntegralCurveAt p.1).hasMFDerivAt
      have d2 : HasMFDerivAt (BundleModel I) 𝓘(ℝ, Phase E) (c ∘ Subtype.val) z
          (mfderiv (BundleModel I) 𝓘(ℝ, Phase E) c z) :=
        hasMFDerivAt_comp_val (mdifferentiableAt_extChartAt zchart).hasMFDerivAt
      have d3 : HasFDerivAt ((c ∘ Subtype.val) ∘ fun s => φ s yP)
          ((mfderiv (BundleModel I) 𝓘(ℝ, Phase E) c z).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight w)) p.1 :=
        hasMFDerivAt_iff_hasFDerivAt.mp (d2.comp p.1 d1)
      have d4 : HasDerivAt ((c ∘ Subtype.val) ∘ fun s => φ s yP)
          (mfderiv (BundleModel I) 𝓘(ℝ, Phase E) c z w) p.1 := by
        have h := d3.hasDerivAt
        have e1 : ((mfderiv (BundleModel I) 𝓘(ℝ, Phase E) c z).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight w)) 1 = mfderiv (BundleModel I) 𝓘(ℝ, Phase E) c z w := by
          change mfderiv (BundleModel I) 𝓘(ℝ, Phase E) c z ((1 : ℝ →L[ℝ] ℝ).smulRight w 1) = _
          rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_smul]
        exact h.congr_deriv e1
      refine d4.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      exact congrArg c (Φ_eq s yP)
    have hs := chartSmooth a p hp
    have vel' : HasDerivAt (fun s => chartFlow I a Φ (s, p.2))
        (fderiv ℝ (chartFlow I a Φ) p (1, 0)) p.1 :=
      (hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq p.1
        ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)) (Prod.eta p)
    have same : fderiv ℝ (chartFlow I a Φ) p (1, 0) =
        mfderiv (BundleModel I) 𝓘(ℝ, Phase E) c z w := vel'.unique vel
    have value : chartFlow I a Φ p = c z := congrArg c atp
    rw [same, value]
    exact ham a z zsrc
  · -- The two alternatives for the constructed flow
    intro y hy
    let yP : P := ⟨y, hy⟩
    rcases orbits yP with fixed | ⟨T, hT, γ, h0, hTy, hγ⟩
    · right
      intro t _
      have same := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv1 (curve yP)
        (isMIntegralCurve_const fixed) (zero yP)
      calc Φ t y = φ t yP := Φ_eq t yP
        _ = y := congrArg Subtype.val (congrFun same t)
    · left
      obtain ⟨η, hη0, period, hη⟩ :=
        ReturnExtension.exists_periodic_integral_curve hv1 hT hγ (hTy.trans h0.symm)
      have same := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv1 (curve yP) hη
        ((zero yP).trans (hη0.trans h0).symm)
      refine ⟨T, hT, hy, ?_⟩
      calc Φ T y = φ T yP := Φ_eq T yP
        _ = η T := congrArg Subtype.val (congrFun same T)
        _ = η 0 := by simpa using period 0
        _ = y := congrArg Subtype.val (hη0.trans h0)

section Ricci

variable [PreconnectedSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [PreconnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
/-- Nonzero covectors form an open subset of the cotangent bundle; no metric is used. -/
theorem isOpen_punctured : IsOpen {p : BundleSpace I M | p.2 ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  let e := trivializationAt (E →L[ℝ] ℝ) (Fiber I : M → Type _) a.1
  have key (z : BundleSpace I M) (hz : z.1 ∈ e.baseSet) : (e z).2 ≠ 0 ↔ z.2 ≠ 0 := by
    change (e ⟨z.1, z.2⟩).2 ≠ 0 ↔ z.2 ≠ 0
    have h := e.continuousLinearEquivAt_apply ℝ z.1 hz
    have value : (e ⟨z.1, z.2⟩).2 = e.continuousLinearEquivAt ℝ z.1 hz z.2 := by rw [h]
    rw [value]
    exact not_congr (e.continuousLinearEquivAt ℝ z.1 hz).map_eq_zero_iff
  have hb : a.1 ∈ e.baseSet := mem_baseSet_trivializationAt _ _ a.1
  have hs : e.source ∈ 𝓝 a := e.open_source.mem_nhds (e.mem_source.mpr hb)
  have hc : ContinuousAt (fun z => (e z).2) a :=
    continuous_snd.continuousAt.comp (e.continuousOn.continuousAt hs)
  filter_upwards [hs, hc.eventually_ne ((key a hb).mpr ha)] with z hz hne
  exact (key z (e.mem_source.mp hz)).mp hne

/-- The punctured cotangent bundle as an open submanifold. -/
def punctured : Opens (BundleSpace I M) := ⟨{p | p.2 ≠ 0}, isOpen_punctured I⟩

/-- **Rigidity from a Hamiltonian vector field.** Let `v` be a C² vector field
on the punctured cotangent bundle satisfying `ι_v ω = dH` for the intrinsic Ricci
quotient. If every trajectory of `v` is stationary or returns at a positive time,
the metric is Einstein. No flow is assumed. -/
theorem metricRicci_rigidity_of_hamiltonian_field
    (v : (z : punctured I (M := M)) → TangentSpace (BundleModel I) z)
    (hv : ContMDiff (BundleModel I) (BundleModel I).tangent 2
      (fun z => (⟨z, v z⟩ : TangentBundle (BundleModel I) (punctured I (M := M)))))
    (ham : IsHamiltonianField I (punctured I) (hamiltonian I (RicciTensor.metricRicci I)) v)
    (orbits : ∀ y, v y = 0 ∨ Returns I (punctured I) v y) :
    ∃ c : ℝ, ∀ x : M, RicciTensor.metricRicci I x = c • innerₗ (TangentSpace I x) := by
  obtain ⟨D, φ, F, alternatives⟩ := exists_canonicalFlow I (punctured I) _ v hv ham orbits
  exact metricRicci_rigidity_of_canonical_flow I F alternatives

end Ricci

end Taghavi.FieldRigidity
