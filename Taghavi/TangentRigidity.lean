module

public import Taghavi.RicciEinstein
public import Taghavi.TangentTransfer

/-! The periodic-or-stationary criterion on the punctured tangent bundle. -/

@[expose] public section
noncomputable section

namespace Taghavi.TangentRigidity

open Bundle Cotangent Set Filter InnerProductSpace
open scoped Manifold ContDiff Topology
open TangentTransfer Musical SymplecticChart

set_option backward.isDefEq.respectTransparency false

variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
  (I : ModelWithCorners ℝ E K) [TopologicalSpace M] [ChartedSpace K M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [PreconnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

local notation "energy" => Musical.hamiltonian I (RicciTensor.metricRicci I)
local notation "PhaseDomain" => puncturedTangent (M := M) I

/-- The Hamiltonian field of the Ricci quotient for the metric pullback of the canonical form. -/
abbrev ricciFieldTM (v : PhaseDomain) : TangentSpace (I.prod 𝓘(ℝ, E)) v :=
  tangentField I energy v

/-- Every initial point is stationary or lies on a trajectory which returns at a positive time. -/
def stationaryOrReturningTM : Prop :=
  ∀ v : PhaseDomain, ricciFieldTM I v = 0 ∨
    ∃ T : ℝ, 0 < T ∧ ∃ γ : ℝ → PhaseDomain, γ 0 = v ∧ γ T = v ∧
      ∀ t ∈ Icc 0 T, IsMIntegralCurveAt γ (ricciFieldTM I) t

private theorem cotangentField_zero_of_einstein (c : ℝ)
    (hc : ∀ x : M, RicciTensor.metricRicci I x = c • innerₗ (TangentSpace I x))
    (p : FieldRigidity.punctured I (M := M)) :
    SymplecticChart.ricciField I (p : BundleSpace I M) = 0 := by
  have hconst (z : FieldRigidity.punctured I (M := M)) : energy (z : BundleSpace I M) = c := by
    let v := psharp I z
    have hz : flat I (v : TangentBundle I M) = (z : BundleSpace I M) := flat_sharp I (z : BundleSpace I M)
    rw [← hz, Musical.hamiltonian_flat, hc]
    simp only [LinearMap.smul_apply, smul_eq_mul, innerₗ_apply_apply, real_inner_self_eq_norm_sq]
    exact mul_div_cancel_right₀ c (pow_ne_zero _ (norm_ne_zero_iff.mpr v.2))
  have hzero : FieldRigidity.IsHamiltonianField I (FieldRigidity.punctured I (M := M))
      energy (fun _ => 0) := by
    intro a z haz
    let e := extChartAt (BundleModel I) a
    have hg : ContinuousAt e.symm (e z) :=
      (contMDiffAt_chart_symm I a (e.map_source haz)).continuousAt
    have hp : (FieldRigidity.punctured I (M := M) : Set (BundleSpace I M)) ∈ 𝓝 (e.symm (e z)) := by
      rw [e.left_inv haz]
      exact (FieldRigidity.punctured I (M := M)).isOpen.mem_nhds z.2
    have hp' : ∀ᶠ w in 𝓝 (e z), e.symm w ∈ FieldRigidity.punctured I :=
      hg.preimage_mem_nhds hp
    have he : energy ∘ e.symm =ᶠ[𝓝 (e z)] (fun _ => c) :=
      hp'.mono fun w hw => hconst ⟨e.symm w, hw⟩
    simpa only [map_zero, omega_zero] using (hasFDerivAt_const c (e z)).congr_of_eventuallyEq he
  exact (SymplecticChart.eq_hamField_of_isHamiltonianField I hzero p).symm

/-- The first trajectory question on the original tangent phase space is equivalent to Einstein. -/
theorem stationaryOrReturningTM_iff_einstein :
    stationaryOrReturningTM (M := M) I ↔
      ∃ c : ℝ, ∀ x : M, RicciTensor.metricRicci I x = c • innerₗ (TangentSpace I x) := by
  constructor
  · intro h
    apply RicciEinstein.metricRicci_rigidity I
    intro z
    rcases h (psharp I z) with hs | ⟨T, hT, γ, h₀, hTγ, hγ⟩
    · left
      have he := mfderiv_flat_tangentField I energy (psharp I z)
      rw [show tangentField I energy (psharp I z) = 0 from hs, map_zero] at he
      have h' : cotangentField I energy (pflat I (psharp I z)) = 0 := he.symm
      rwa [pflat_psharp] at h'
    · right
      refine ⟨T, hT, fun t => pflat I (γ t), ?_, ?_, fun t ht => ?_⟩
      · simp only [h₀, pflat_psharp]
      · simp only [hTγ, pflat_psharp]
      · exact isMIntegralCurveAt_pflat I (hγ t ht)
  · rintro ⟨c, hc⟩ v
    left
    change mfderiv (BundleModel I) (I.prod 𝓘(ℝ, E)) (sharp I) (flat I (v : TangentBundle I M))
        (SymplecticChart.ricciField I (flat I (v : TangentBundle I M))) = 0
    rw [show SymplecticChart.ricciField I (flat I (v : TangentBundle I M)) = 0 from
      cotangentField_zero_of_einstein I c hc (pflat I v), map_zero]

end Taghavi.TangentRigidity
