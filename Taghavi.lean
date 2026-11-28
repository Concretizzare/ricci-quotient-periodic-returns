module

public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Compactness.Lindelof
public import Taghavi.Rank

/-! # Countability of transverse returns

`R` is a set of pairs (arc parameter, return time). Near each pair, the return
condition implies that a local coordinate difference vanishes. The caller must
provide this difference and prove that its derivative at the pair is injective.
The equations and derivatives may vary from one chart to the next.
-/


@[expose] public section

namespace Taghavi
open Set Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : Set (ℝ × ℝ)}
variable (localEquations : ∀ x ∈ R, ∃ (F : ℝ × ℝ → V) (L : (ℝ × ℝ) →L[ℝ] V),
    HasFDerivAt F L x ∧ Function.Injective L ∧ (∀ᶠ y in 𝓝 x, y ∈ R → F y = 0))
include localEquations

/-- Each parameter-time pair is isolated from all the other returns. -/
theorem discrete_returns : IsDiscrete R := by
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  obtain ⟨F, L, hd, hinj, hz⟩ := localEquations x hx
  obtain ⟨C, _, hC⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hinj
  have hn : ∀ᶠ y in 𝓝[≠] x, F y ≠ 0 := hd.eventually_ne ⟨C, hC⟩
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [hn, hz.filter_mono nhdsWithin_le_nhds] with y hne hzero
  exact fun hy => hne (hzero hy)

/-- At most countably many arc parameters admit any return. -/
theorem countable_return_parameters : (Prod.fst '' R).Countable := by
  have pairs : R.Countable := IsLindelof.of_coe.countable_of_isDiscrete (discrete_returns localEquations)
  exact pairs.image Prod.fst

/-- Every nondegenerate interval contains an arc parameter with no return. -/
theorem exists_parameter_without_return {a b : ℝ} (hab : a < b) :
    ∃ s ∈ Ioo a b, ∀ t : ℝ, (s, t) ∉ R := by
  by_contra! h
  have included : Ioo a b ⊆ Prod.fst '' R := by
    intro s hs
    obtain ⟨t, ht⟩ := h s hs
    exact ⟨(s, t), ht, rfl⟩
  exact (not_le_of_gt hab) (Cardinal.Real.Ioo_countable_iff.mp ((countable_return_parameters localEquations).mono included))

omit localEquations

/-- Actual returns of a parametrized family in coordinates, restricted to the chosen
arc and flow domain. For positive returns include the condition on time in `domain`. -/
def returnPairs (flow : ℝ × V → V) (arc : ℝ → V) (domain : Set (ℝ × ℝ)) :
    Set (ℝ × ℝ) :=
  {z | z ∈ domain ∧ flow (z.2, arc z.1) = arc z.1}

/-- The chain rule computes the derivative of `flow (t, arc s) - arc s`. A covector
that distinguishes its two columns gives countably many returning parameters.
The input includes derivatives of the arc and the coordinate flow; the geometric
pullback formula supplies the three scalar and vector conditions on these derivatives. -/
theorem coordinate_return_obstruction
    (flow : ℝ × V → V) (arc : ℝ → V) (domain : Set (ℝ × ℝ))
    (data : ∀ z ∈ returnPairs flow arc domain,
      ∃ (A : ℝ →L[ℝ] V) (B : (ℝ × V) →L[ℝ] V) (θ : V →L[ℝ] ℝ),
        HasFDerivAt arc A z.1 ∧ HasFDerivAt flow B (z.2, arc z.1) ∧
        θ (B (0, A 1) - A 1) ≠ 0 ∧ θ (B (1, 0)) = 0 ∧ B (1, 0) ≠ 0) :
    (Prod.fst '' returnPairs flow arc domain).Countable ∧
    ∀ a b : ℝ, a < b → ∃ s ∈ Ioo a b, ∀ t : ℝ, (s, t) ∉ returnPairs flow arc domain := by
  let R := returnPairs flow arc domain
  have charts (z : ℝ × ℝ) (hz : z ∈ R) :
      ∃ (F : ℝ × ℝ → V) (L : (ℝ × ℝ) →L[ℝ] V),
        HasFDerivAt F L z ∧ Function.Injective L ∧ (∀ᶠ y in 𝓝 z, y ∈ R → F y = 0) := by
    obtain ⟨A, B, θ, hA, hB, detected, killed, moving⟩ := data z hz
    let first := ContinuousLinearMap.fst ℝ ℝ ℝ
    let second := ContinuousLinearMap.snd ℝ ℝ ℝ
    let T := A.comp first
    let L := B.comp (second.prod T) - T
    have dArc : HasFDerivAt (fun x : ℝ × ℝ => arc x.1) T z := hA.comp z hasFDerivAt_fst
    have dFlow := hB.comp z (hasFDerivAt_snd.prodMk dArc)
    refine ⟨fun x => flow (x.2, arc x.1) - arc x.1, L, dFlow.sub dArc, ?_, ?_⟩
    · apply returnDerivative_injective L θ
      · simpa [L, T, first, second] using detected
      · simpa [L, T, first, second] using killed
      · simpa [L, T, first, second] using moving
    · exact Eventually.of_forall (fun _ hy => sub_eq_zero.mpr hy.2)
  exact ⟨countable_return_parameters charts, fun _ _ hab => exists_parameter_without_return charts hab⟩

/-- A C¹ energy is constant on a connected open chart if every regular point has
a positive return and the return derivatives satisfy the stated pullback identity.
`available` records times for which the coordinate flow is defined. -/
theorem constant_of_periodic_coordinate_flow
    (H : V → ℝ) (flow : ℝ × V → V) (available : Set (ℝ × V))
    (U : Set V) (hU : IsOpen U) (connected : IsPreconnected U) (hH : ContDiffOn ℝ 1 H U)
    (periodic : ∀ x ∈ U, fderiv ℝ H x ≠ 0 →
      ∃ t : ℝ, 0 < t ∧ (t, x) ∈ available ∧ flow (t, x) = x)
    (pullback : ∀ x ∈ U, fderiv ℝ H x ≠ 0 → ∀ t : ℝ, 0 < t →
      (t, x) ∈ available → flow (t, x) = x →
      ∃ (B : (ℝ × V) →L[ℝ] V) (θ : V →L[ℝ] ℝ), HasFDerivAt flow B (t, x) ∧
        (∀ w, θ (B (0, w)) = θ w - t * fderiv ℝ H x w) ∧
        θ (B (1, 0)) = 0 ∧ B (1, 0) ≠ 0) :
    ∃ c : ℝ, ∀ x ∈ U, H x = c := by
  apply hU.exists_is_const_of_fderiv_eq_zero connected (hH.differentiableOn (by decide))
  intro q hq
  change fderiv ℝ H q = 0
  by_contra nonzero
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ H q v ≠ 0 := by
    by_contra! allZero
    exact nonzero (ContinuousLinearMap.ext allZero)
  -- The straight line in direction v is transverse on a whole interval about 0.
  let A := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let arc (s : ℝ) := q + A s
  have atZero : arc 0 = q := by simp [arc]
  have hA (s : ℝ) : HasFDerivAt arc A s := A.hasFDerivAt.const_add q
  have cont : ContinuousAt arc 0 := (hA 0).continuousAt
  have dcont : ContinuousAt (fderiv ℝ H) (arc 0) := by
    rw [atZero]
    exact (hH.continuousOn_fderiv_of_isOpen hU (by decide)).continuousAt (hU.mem_nhds hq)
  have evalCont : ContinuousAt (fun s => fderiv ℝ H (arc s) v) 0 :=
    (dcont.comp cont).clm_apply continuousAt_const
  have near : {s | arc s ∈ U ∧ fderiv ℝ H (arc s) v ≠ 0} ∈ 𝓝 (0 : ℝ) := by
    have inU : ∀ᶠ s in 𝓝 (0 : ℝ), arc s ∈ U := cont (hU.mem_nhds (atZero ▸ hq))
    exact inU.and (evalCont.eventually_ne (atZero ▸ hv))
  obtain ⟨a, b, hab, good⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  let domain : Set (ℝ × ℝ) := {z | z.1 ∈ Ioo a b ∧ 0 < z.2 ∧ (z.2, arc z.1) ∈ available}
  have regular (s : ℝ) (hs : s ∈ Ioo a b) : fderiv ℝ H (arc s) ≠ 0 := by
    intro zero
    exact (good hs).2 (by simp [zero])
  have obstruction := coordinate_return_obstruction flow arc domain
  have data : ∀ z ∈ returnPairs flow arc domain,
      ∃ (A' : ℝ →L[ℝ] V) (B : (ℝ × V) →L[ℝ] V) (θ : V →L[ℝ] ℝ),
        HasFDerivAt arc A' z.1 ∧ HasFDerivAt flow B (z.2, arc z.1) ∧
        θ (B (0, A' 1) - A' 1) ≠ 0 ∧ θ (B (1, 0)) = 0 ∧ B (1, 0) ≠ 0 := by
    intro z hz
    obtain ⟨⟨hs, ht, hd⟩, he⟩ := hz
    obtain ⟨B, θ, dB, hθ, hX, hm⟩ :=
      pullback (arc z.1) (good hs).1 (regular _ hs) z.2 ht hd he
    refine ⟨A, B, θ, hA _, dB, ?_, hX, hm⟩
    rw [map_sub, hθ, show A 1 = v by simp [A]]
    have hv' := (good hs).2
    exact sub_ne_zero.mpr (fun he => (mul_ne_zero ht.ne' hv') (sub_eq_self.mp he))
  obtain ⟨s, hs, noReturn⟩ := (obstruction data).2 a b (lt_trans hab.1 hab.2)
  obtain ⟨t, ht, hd, he⟩ := periodic (arc s) (good hs).1 (regular _ hs)
  exact noReturn t ⟨⟨hs, ht, hd⟩, he⟩

end Taghavi
