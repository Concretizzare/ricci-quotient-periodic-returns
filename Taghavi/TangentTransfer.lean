module

public import Taghavi.TaghaviTarget

/-! # The problem on `TM ∖ 0` (as asked in MO 473763), transported by `♭/♯`

MO 473763 is stated on `TM ∖ 0` with "the natural symplectic structure". For a Riemannian manifold
this is `ω_TM = ♭*ω`, the pullback of the canonical form of `T*M` by the musical map `♭`, and the
Hamiltonian is `H_TM(v) = Ric(v,v)/|v|² = H(♭ v)` (`Musical.hamiltonian_flat`).

**Precise definition used here.** The charts `c_a ∘ ♭` (`c_a` a standard cotangent chart) are
Darboux charts of `(TM ∖ 0, ♭*ω)`: in them `♭*ω` is the constant form `omega`, and `H_TM` reads
`H ∘ c_a⁻¹`. A vector field `X` on `TM ∖ 0` is **Hamiltonian for `H_TM` and `♭*ω`**
(`IsTransportedHamiltonianField`) if `ι_X (♭*ω) = d H_TM` in each of these charts, with the
derivative `mfderiv (c_a ∘ ♭)` computed in Mathlib's smooth structure of `TangentBundle I M`.

Proved here, for any manifold with a smooth metric:
* `tangentField H = d♯ (hamField H ∘ ♭)` satisfies the definition (`isTransportedHamiltonianField_tangentField`)
  and is the only field that does (`eq_tangentField_of_isTransportedHamiltonianField`), if `H` is
  differentiable on the punctured cotangent bundle;
* `♭` and `♯` exchange integral curves (`isMIntegralCurveAt_flat`, `isMIntegralCurveAt_sharp`);
* for `S² × S¹`: `RicciCompactOrbits ↔ RicciCompactOrbitsTM` (`ricciCompactOrbitsTM_iff`), hence
  `CompactVariant ↔ CompactVariantTM` (`compactVariantTM_iff`).
-/

@[expose] public section
noncomputable section

namespace Taghavi.TangentTransfer
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter Function TopologicalSpace Cotangent Musical SymplecticChart
open scoped Manifold Bundle Topology ContDiff

section Opens

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {U : Opens N}

/-- A curve into an open subset has the manifold derivative of its composite with the inclusion,
and conversely (the charts of `U` are restrictions of those of `N`). -/
theorem hasMFDerivAt_val_iff {γ : ℝ → U} {t : ℝ} {L : ℝ →L[ℝ] E'} :
    HasMFDerivAt 𝓘(ℝ, ℝ) J (fun s => (γ s : N)) t L ↔ HasMFDerivAt 𝓘(ℝ, ℝ) J γ t L := by
  have hw : writtenInExtChartAt 𝓘(ℝ, ℝ) J t γ =
      writtenInExtChartAt 𝓘(ℝ, ℝ) J t (fun s => (γ s : N)) := rfl
  constructor
  · intro h
    exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h.1, hw ▸ h.2⟩
  · intro h
    exact ⟨continuous_subtype_val.continuousAt.comp h.1, hw ▸ h.2⟩

end Opens

variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
  (I : ModelWithCorners ℝ E K) [TopologicalSpace M] [ChartedSpace K M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-! ## The punctured tangent bundle and the transported field -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Nonzero tangent vectors form an open subset; no metric is used. -/
theorem isOpen_puncturedTangent : IsOpen {v : TangentBundle I M | v.2 ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  let e := trivializationAt E (TangentSpace I : M → Type _) a.1
  have key (z : TangentBundle I M) (hz : z.1 ∈ e.baseSet) : (e z).2 ≠ 0 ↔ z.2 ≠ 0 := by
    change (e ⟨z.1, z.2⟩).2 ≠ 0 ↔ z.2 ≠ 0
    have h := e.continuousLinearEquivAt_apply ℝ z.1 hz
    have value : (e ⟨z.1, z.2⟩).2 = e.continuousLinearEquivAt ℝ z.1 hz z.2 := by rw [h]
    rw [value]
    exact not_congr (e.continuousLinearEquivAt ℝ z.1 hz).map_eq_zero_iff
  have hb : a.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ a.1
  have hs : e.source ∈ 𝓝 a := e.open_source.mem_nhds (e.mem_source.mpr hb)
  have hc : ContinuousAt (fun z => (e z).2) a :=
    continuous_snd.continuousAt.comp (e.continuousOn.continuousAt hs)
  filter_upwards [hs, hc.eventually_ne ((key a hb).mpr ha)] with z hz hne
  exact (key z (e.mem_source.mp hz)).mp hne

/-- `TM ∖ 0` as an open submanifold of Mathlib's tangent bundle. -/
def puncturedTangent : Opens (TangentBundle I M) :=
  ⟨{v | v.2 ≠ 0}, isOpen_puncturedTangent (M := M) I⟩

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-! ## Derivatives of the musical maps -/

theorem mdifferentiableAt_flat (v : TangentBundle I M) :
    MDifferentiableAt (I.prod 𝓘(ℝ, E)) (BundleModel I) (flat I) v :=
  ((contMDiff_flat (M := M) (n := ∞) I) v).mdifferentiableAt (by simp)

theorem mdifferentiableAt_sharp (p : BundleSpace I M) :
    MDifferentiableAt (BundleModel I) (I.prod 𝓘(ℝ, E)) (sharp I) p :=
  ((contMDiff_sharp (M := M) (n := ∞) I) p).mdifferentiableAt (by simp)

theorem mfderiv_flat_sharp_apply (p : BundleSpace I M) (w : TangentSpace (BundleModel I) p) :
    mfderiv (I.prod 𝓘(ℝ, E)) (BundleModel I) (flat I) (sharp I p)
      (mfderiv (BundleModel I) (I.prod 𝓘(ℝ, E)) (sharp I) p w) = w := by
  have h := mfderiv_comp p (mdifferentiableAt_flat I (sharp I p)) (mdifferentiableAt_sharp I p)
  have hid : flat I ∘ sharp I = id := funext (flat_sharp (M := M) I)
  rw [hid, mfderiv_id] at h
  exact (congrArg (fun L => L w) h).symm

theorem mfderiv_sharp_flat_apply (v : TangentBundle I M) (u : TangentSpace (I.prod 𝓘(ℝ, E)) v) :
    mfderiv (BundleModel I) (I.prod 𝓘(ℝ, E)) (sharp I) (flat I v)
      (mfderiv (I.prod 𝓘(ℝ, E)) (BundleModel I) (flat I) v u) = u := by
  have h := mfderiv_comp v (mdifferentiableAt_sharp I (flat I v)) (mdifferentiableAt_flat I v)
  have hid : sharp I ∘ flat I = id := funext (sharp_flat (M := M) I)
  rw [hid, mfderiv_id] at h
  exact (congrArg (fun L => L u) h).symm

/-- `♭ : TM ∖ 0 → T*M ∖ 0`. -/
def pflat (v : puncturedTangent (M := M) I) : FieldRigidity.punctured I (M := M) :=
  ⟨flat I v.1, (flat_ne_zero I v.1).2 v.2⟩

/-- `♯ : T*M ∖ 0 → TM ∖ 0`. -/
def psharp (z : FieldRigidity.punctured I (M := M)) : puncturedTangent (M := M) I :=
  ⟨sharp I z.1, (sharp_ne_zero I z.1).2 z.2⟩

@[simp] theorem pflat_psharp (z : FieldRigidity.punctured I (M := M)) : pflat I (psharp I z) = z :=
  Subtype.ext (flat_sharp I z.1)

@[simp] theorem psharp_pflat (v : puncturedTangent (M := M) I) : psharp I (pflat I v) = v :=
  Subtype.ext (sharp_flat I v.1)

/-- **The Hamiltonian field of `H ∘ ♭` for `♭*ω` on `TM ∖ 0`:** `d♯ (hamField H (♭ v))`. -/
def tangentField (H : BundleSpace I M → ℝ) (v : puncturedTangent (M := M) I) :
    TangentSpace (I.prod 𝓘(ℝ, E)) v :=
  mfderiv (BundleModel I) (I.prod 𝓘(ℝ, E)) (sharp I) (flat I v.1) (hamField I H (flat I v.1))

/-- `♭` maps the transported field to the canonical one. -/
theorem mfderiv_flat_tangentField (H : BundleSpace I M → ℝ) (v : puncturedTangent (M := M) I) :
    mfderiv (I.prod 𝓘(ℝ, E)) (BundleModel I) (flat I) v.1 (tangentField I H v) =
      hamField I H (flat I v.1) := by
  have key := mfderiv_flat_sharp_apply I (flat I v.1) (hamField I H (flat I v.1))
  rwa [sharp_flat] at key

/-! ## Precise definition of the Hamiltonian field on `TM ∖ 0` and its characterization -/

/-- **Hamilton's equation `ι_X (♭*ω) = d(H ∘ ♭)` on `TM ∖ 0`**, written in the Darboux charts
`c_a ∘ ♭`. -/
def IsTransportedHamiltonianField (H : BundleSpace I M → ℝ)
    (X : (v : puncturedTangent (M := M) I) → TangentSpace (I.prod 𝓘(ℝ, E)) v) :
    Prop :=
  ∀ (a : BundleSpace I M) (v : puncturedTangent (M := M) I),
    flat I v.1 ∈ (extChartAt (BundleModel I) a).source →
    HasFDerivAt (H ∘ (extChartAt (BundleModel I) a).symm)
      (omega (mfderiv (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, Phase E) (extChartAt (BundleModel I) a ∘ flat I) v.1
        (X v)))
      (extChartAt (BundleModel I) a (flat I v.1))

theorem mfderiv_chart_flat (a : BundleSpace I M) (v : TangentBundle I M)
    (hv : flat I v ∈ (extChartAt (BundleModel I) a).source)
    (u : TangentSpace (I.prod 𝓘(ℝ, E)) v) :
    mfderiv (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, Phase E) (extChartAt (BundleModel I) a ∘ flat I) v u =
      mfderiv (BundleModel I) 𝓘(ℝ, Phase E) (extChartAt (BundleModel I) a) (flat I v)
        (mfderiv (I.prod 𝓘(ℝ, E)) (BundleModel I) (flat I) v u) := by
  have hc : MDifferentiableAt (BundleModel I) 𝓘(ℝ, Phase E) (extChartAt (BundleModel I) a)
      (flat I v) := mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hv)
  rw [mfderiv_comp v hc (mdifferentiableAt_flat I v)]
  rfl

/-- The derivative of a cotangent chart at its own centre is the identity. -/
theorem mfderiv_chart_center (z : BundleSpace I M) :
    mfderiv (BundleModel I) 𝓘(ℝ, Phase E) (extChartAt (BundleModel I) z) z =
      ContinuousLinearMap.id ℝ (Phase E) := by
  have hzz : z ∈ (extChartAt (BundleModel I) z).source := mem_extChartAt_source _
  rw [mfderiv_chart_eq I hzz]
  have ev : transition I z z =ᶠ[𝓝 (extChartAt (BundleModel I) z z)] id := by
    filter_upwards [extChartAt_target_mem_nhds (I := BundleModel I) z] with x hx
    exact (extChartAt (BundleModel I) z).right_inv hx
  rw [ev.fderiv_eq, fderiv_id]

/-- **Characterization.** If `H` is differentiable on `T*M ∖ 0`, a field on `TM ∖ 0` satisfies
Hamilton's equation for `♭*ω` iff `♭` maps it to the canonical Hamiltonian field. -/
theorem isTransportedHamiltonianField_iff {H : BundleSpace I M → ℝ}
    (hH : ∀ z ∈ FieldRigidity.punctured I (M := M), MDifferentiableAt (BundleModel I) 𝓘(ℝ, ℝ) H z)
    (X : (v : puncturedTangent (M := M) I) → TangentSpace (I.prod 𝓘(ℝ, E)) v) :
    IsTransportedHamiltonianField I H X ↔
      ∀ v, mfderiv (I.prod 𝓘(ℝ, E)) (BundleModel I) (flat I) v.1 (X v) = hamField I H (flat I v.1) := by
  constructor
  · intro hX v
    have hvv : flat I v.1 ∈ (extChartAt (BundleModel I) (flat I v.1)).source := mem_extChartAt_source _
    have h := hX (flat I v.1) v hvv
    rw [mfderiv_chart_flat I _ v.1 hvv, mfderiv_chart_center I (flat I v.1)] at h
    apply omega_injective'
    rw [hamField, chartField, omega_omegaEquiv_symm]
    exact h.fderiv.symm
  · intro hX a v hv
    rw [mfderiv_chart_flat I _ v.1 hv, hX v, mfderiv_chart_hamField I (z := flat I v.1) (hH _ (pflat I v).2) hv,
      chartField, omega_omegaEquiv_symm]
    exact (differentiableAt_chart_hamiltonian I (y := flat I v.1) (hH _ (pflat I v).2) hv).hasFDerivAt

/-- **Existence:** the transported field satisfies Hamilton's equation for `♭*ω`. -/
theorem isTransportedHamiltonianField_tangentField {H : BundleSpace I M → ℝ}
    (hH : ∀ z ∈ FieldRigidity.punctured I (M := M), MDifferentiableAt (BundleModel I) 𝓘(ℝ, ℝ) H z) :
    IsTransportedHamiltonianField I H (tangentField I H) :=
  (isTransportedHamiltonianField_iff I hH _).2 (mfderiv_flat_tangentField I H)

/-- **Uniqueness:** it is the only such field. -/
theorem eq_tangentField_of_isTransportedHamiltonianField {H : BundleSpace I M → ℝ}
    (hH : ∀ z ∈ FieldRigidity.punctured I (M := M), MDifferentiableAt (BundleModel I) 𝓘(ℝ, ℝ) H z)
    {X : (v : puncturedTangent (M := M) I) → TangentSpace (I.prod 𝓘(ℝ, E)) v}
    (hX : IsTransportedHamiltonianField I H X) (v : puncturedTangent (M := M) I) :
    X v = tangentField I H v := by
  have h := (isTransportedHamiltonianField_iff I hH X).1 hX v
  have key := mfderiv_sharp_flat_apply I v.1 (X v)
  rw [h] at key
  exact key.symm

/-! ## Integral curves correspond under `♭` and `♯` -/

/-- The canonical Hamiltonian field on `T*M ∖ 0` (as `ProductTransfer.canonicalField`). -/
def cotangentField (H : BundleSpace I M → ℝ) (z : FieldRigidity.punctured I (M := M)) :
    TangentSpace (BundleModel I) z :=
  hamField I H z

theorem hasMFDerivAt_pflat {H : BundleSpace I M → ℝ} {γ : ℝ → puncturedTangent (M := M) I} {t : ℝ}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (tangentField I H (γ t)))) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (BundleModel I) (fun s => pflat I (γ s)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (cotangentField I H (pflat I (γ t)))) := by
  have h1 := hasMFDerivAt_val_iff.mpr h
  have h2 := (mdifferentiableAt_flat I (γ t).1).hasMFDerivAt.comp t h1
  refine hasMFDerivAt_val_iff.mp (h2.congr_mfderiv ?_)
  refine ContinuousLinearMap.ext fun (r : ℝ) => ?_
  change mfderiv (I.prod 𝓘(ℝ, E)) (BundleModel I) (flat I) (γ t).1 (r • tangentField I H (γ t)) =
    r • cotangentField I H (pflat I (γ t))
  rw [map_smul, mfderiv_flat_tangentField]
  rfl

theorem hasMFDerivAt_psharp {H : BundleSpace I M → ℝ} {δ : ℝ → FieldRigidity.punctured I (M := M)}
    {t : ℝ}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) (BundleModel I) δ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (cotangentField I H (δ t)))) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) (fun s => psharp I (δ s)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (tangentField I H (psharp I (δ t)))) := by
  have h1 := hasMFDerivAt_val_iff.mpr h
  have h2 := (mdifferentiableAt_sharp I (δ t).1).hasMFDerivAt.comp t h1
  refine hasMFDerivAt_val_iff.mp (h2.congr_mfderiv ?_)
  refine ContinuousLinearMap.ext fun (r : ℝ) => ?_
  change mfderiv (BundleModel I) (I.prod 𝓘(ℝ, E)) (sharp I) (δ t).1 (r • cotangentField I H (δ t)) =
    r • tangentField I H (psharp I (δ t))
  rw [map_smul]
  congr 1
  show mfderiv (BundleModel I) (I.prod 𝓘(ℝ, E)) (sharp I) (δ t).1 (hamField I H (δ t).1) =
    mfderiv (BundleModel I) (I.prod 𝓘(ℝ, E)) (sharp I) (flat I (sharp I (δ t).1))
      (hamField I H (flat I (sharp I (δ t).1)))
  rw [flat_sharp]

theorem isMIntegralCurveAt_pflat {H : BundleSpace I M → ℝ} {γ : ℝ → puncturedTangent (M := M) I}
    {t : ℝ} (h : IsMIntegralCurveAt γ (tangentField I H) t) :
    IsMIntegralCurveAt (fun s => pflat I (γ s)) (cotangentField I H) t :=
  h.mono fun _ hs => hasMFDerivAt_pflat I hs

theorem isMIntegralCurve_pflat {H : BundleSpace I M → ℝ} {γ : ℝ → puncturedTangent (M := M) I}
    (h : IsMIntegralCurve γ (tangentField I H)) :
    IsMIntegralCurve (fun s => pflat I (γ s)) (cotangentField I H) :=
  fun t => hasMFDerivAt_pflat I (h t)

theorem isMIntegralCurveAt_psharp {H : BundleSpace I M → ℝ}
    {δ : ℝ → FieldRigidity.punctured I (M := M)} {t : ℝ}
    (h : IsMIntegralCurveAt δ (cotangentField I H) t) :
    IsMIntegralCurveAt (fun s => psharp I (δ s)) (tangentField I H) t :=
  h.mono fun _ hs => hasMFDerivAt_psharp I hs

theorem isMIntegralCurve_psharp {H : BundleSpace I M → ℝ}
    {δ : ℝ → FieldRigidity.punctured I (M := M)} (h : IsMIntegralCurve δ (cotangentField I H)) :
    IsMIntegralCurve (fun s => psharp I (δ s)) (tangentField I H) :=
  fun t => hasMFDerivAt_psharp I (h t)

/-! ## `S² × S¹`: the problem on `TM ∖ 0` is equivalent to the one on `T*M ∖ 0` -/

section SphereCircle
open TaghaviTarget ProductLift ProductTransfer

local instance factThree : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩
local instance factTwo : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨by simp⟩

/-- `T(S² × S¹) ∖ 0`. -/
abbrev PT := puncturedTangent (M := S2S1) (ProdModel 2 1)

/-- **All solutions remain in compact sets, on `TM ∖ 0`** (the bundle of the question), for
`H_TM = Ric(v,v)/|v|² = H ∘ ♭` and `ω_TM = ♭*ω`. -/
def RicciCompactOrbitsTM [RiemannianBundle (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x)]
    [IsContMDiffRiemannianBundle (ProdModel 2 1) ∞ (Model 2 1)
      (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x)] : Prop :=
  ∀ v : PT, ∃ K : Set (TangentBundle (ProdModel 2 1) S2S1),
    IsCompact K ∧ K ⊆ (PT : Set (TangentBundle (ProdModel 2 1) S2S1)) ∧
    (v : TangentBundle (ProdModel 2 1) S2S1) ∈ K ∧
    (∃ γ : ℝ → PT, γ 0 = v ∧ IsMIntegralCurve γ (tangentField (ProdModel 2 1)
      (Musical.hamiltonian (ProdModel 2 1) (RicciTensor.metricRicci (ProdModel 2 1))))) ∧
    ∀ (γ : ℝ → PT) (J : Set ℝ), IsOpen J → IsPreconnected J → (0 : ℝ) ∈ J → γ 0 = v →
      (∀ t ∈ J, IsMIntegralCurveAt γ (tangentField (ProdModel 2 1)
        (Musical.hamiltonian (ProdModel 2 1) (RicciTensor.metricRicci (ProdModel 2 1)))) t) →
      ∀ t ∈ J, (γ t : TangentBundle (ProdModel 2 1) S2S1) ∈ K

theorem continuous_sharp' [RiemannianBundle (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x)]
    [IsContMDiffRiemannianBundle (ProdModel 2 1) ∞ (Model 2 1)
      (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x)] : Continuous (sharp (M := S2S1) (ProdModel 2 1)) :=
  (contMDiff_sharp (M := S2S1) (n := ∞) (ProdModel 2 1)).continuous

theorem continuous_flat' [RiemannianBundle (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x)]
    [IsContMDiffRiemannianBundle (ProdModel 2 1) ∞ (Model 2 1)
      (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x)] : Continuous (flat (M := S2S1) (ProdModel 2 1)) :=
  (contMDiff_flat (M := S2S1) (n := ∞) (ProdModel 2 1)).continuous

/-- **Transfer `T*M → TM`.** -/
theorem ricciCompactOrbitsTM_of [RiemannianBundle (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x)]
    [IsContMDiffRiemannianBundle (ProdModel 2 1) ∞ (Model 2 1)
      (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x)]
    (h : RicciCompactOrbits) : RicciCompactOrbitsTM := by
  intro v
  obtain ⟨K, hK, hKsub, hyK, ⟨δ, hδ0, hδ⟩, hall⟩ := h (pflat _ v)
  refine ⟨sharp _ '' K, hK.image continuous_sharp', ?_, ⟨_, hyK, sharp_flat _ v.1⟩,
    ⟨fun s => psharp _ (δ s), ?_, isMIntegralCurve_psharp _ hδ⟩, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (sharp_ne_zero _ z).2 (hKsub hz)
  · simp only [hδ0, psharp_pflat]
  · intro γ J hJ hJc hJ0 hγ0 hγ t ht
    have hδ' := hall (fun s => pflat _ (γ s)) J hJ hJc hJ0 (by simp only [hγ0])
      (fun s hs => isMIntegralCurveAt_pflat _ (hγ s hs)) t ht
    exact ⟨_, hδ', sharp_flat _ (γ t).1⟩

/-- **Transfer `TM → T*M`.** -/
theorem ricciCompactOrbits_of_TM [RiemannianBundle (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x)]
    [IsContMDiffRiemannianBundle (ProdModel 2 1) ∞ (Model 2 1)
      (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x)]
    (h : RicciCompactOrbitsTM) : RicciCompactOrbits := by
  intro y
  obtain ⟨K, hK, hKsub, hvK, ⟨γ, hγ0, hγ⟩, hall⟩ := h (psharp _ y)
  refine ⟨flat _ '' K, hK.image continuous_flat', ?_, ⟨_, hvK, flat_sharp _ y.1⟩,
    ⟨fun s => pflat _ (γ s), ?_, isMIntegralCurve_pflat _ hγ⟩, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (flat_ne_zero _ v).2 (hKsub hv)
  · simp only [hγ0, pflat_psharp]
  · intro δ J hJ hJc hJ0 hδ0 hδ t ht
    have hγ' := hall (fun s => psharp _ (δ s)) J hJ hJc hJ0 (by simp only [hδ0])
      (fun s hs => isMIntegralCurveAt_psharp _ (hδ s hs)) t ht
    exact ⟨_, hγ', flat_sharp _ (δ t).1⟩

theorem ricciCompactOrbitsTM_iff [RiemannianBundle (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x)]
    [IsContMDiffRiemannianBundle (ProdModel 2 1) ∞ (Model 2 1)
      (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x)] :
    RicciCompactOrbitsTM ↔ RicciCompactOrbits :=
  ⟨ricciCompactOrbits_of_TM, ricciCompactOrbitsTM_of⟩

end SphereCircle

open TaghaviTarget ProductLift ProductTransfer in
/-- **The compact variant of MO 473763 on `TM ∖ 0`, witnessed by `S² × S¹`.** -/
def CompactVariantTM : Prop :=
  NoEinsteinMetric (ProdModel 2 1) S2S1 ∧
    ∃ _ : RiemannianBundle (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x),
      ∃ _ : IsContMDiffRiemannianBundle (ProdModel 2 1) ∞ (Model 2 1)
        (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x), RicciCompactOrbitsTM

open TaghaviTarget in
theorem compactVariantTM_iff : CompactVariantTM ↔ CompactVariant := by
  constructor
  · rintro ⟨h, g, hg, hTM⟩
    exact ⟨h, g, hg, ricciCompactOrbits_of_TM hTM⟩
  · rintro ⟨h, g, hg, hT⟩
    exact ⟨h, g, hg, ricciCompactOrbitsTM_of hT⟩

end Taghavi.TangentTransfer
