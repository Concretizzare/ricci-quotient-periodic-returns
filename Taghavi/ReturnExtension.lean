module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-! # Extension of a returning trajectory

An autonomous differential equation is local in a curve and invariant under
translation of the time parameter. Local uniqueness at a positive return glues
the two ends of a trajectory segment. Repeating the segment then supplies a
solution on all of `ℝ`, even when the original time interval was only local.
-/

@[expose] public section
noncomputable section
namespace Taghavi.ReturnExtension
open Filter Function Set
open scoped Topology Manifold

/-- Periodically repeat a segment of a local, translation-invariant equation.
At the seam, its two ends are required to agree as germs. -/
theorem periodic_extension {M : Type*} (Sol : (ℝ → M) → ℝ → Prop)
    (congr : ∀ {γ η : ℝ → M} {t : ℝ}, η =ᶠ[𝓝 t] γ → Sol γ t → Sol η t)
    (translate : ∀ {γ : ℝ → M} {t : ℝ}, Sol γ t → ∀ a : ℝ, Sol (γ ∘ (· + a)) (t - a))
    {γ : ℝ → M} {T : ℝ} (hT : 0 < T) (segment : ∀ r ∈ Ico 0 T, Sol γ r)
    (seam : γ ∘ (· + T) =ᶠ[𝓝 0] γ) :
    ∃ η : ℝ → M, η 0 = γ 0 ∧ Periodic η T ∧ ∀ t, Sol η t := by
  let η (t : ℝ) := γ (toIcoMod hT 0 t)
  have periodic : Periodic η T := fun t => by simp only [η,toIcoMod_add_right]
  have inside {r : ℝ} (hr : r ∈ Ico 0 T) : η r = γ r := by
    change γ (toIcoMod hT 0 r) = γ r
    rw [(toIcoMod_eq_self hT).mpr (by simpa using hr)]
  have near (r : ℝ) (hr : r ∈ Ico 0 T) : η =ᶠ[𝓝 r] γ := by
    rcases hr.1.eq_or_lt with hr0 | hr0
    · subst r
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hT) hT, seam] with s hs he
      by_cases pos : 0 ≤ s
      · exact inside ⟨pos, hs.2⟩
      · calc η s = η (s + T) := (periodic s).symm
             _ = γ (s + T) := inside ⟨by linarith [hs.1], by linarith⟩
             _ = γ s := he
    · filter_upwards [Ioo_mem_nhds hr0 hr.2] with s hs
      exact inside ⟨hs.1.le, hs.2⟩
  refine ⟨η, inside ⟨le_rfl, hT⟩, periodic, ?_⟩
  intro t
  let r := toIcoMod hT 0 t
  let k := toIcoDiv hT 0 t
  have hr : r ∈ Ico 0 T := toIcoMod_mem_Ico' hT t
  have htime : r + k • T = t := toIcoMod_add_toIcoDiv_zsmul hT 0 t
  have repeated := translate (congr (near r hr) (segment r hr)) (-(k • T))
  have fixed : η ∘ (· + -(k • T)) = η := funext (periodic.zsmul k).neg
  rwa [fixed, sub_neg_eq_add, htime] at repeated

variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E K} [TopologicalSpace M] [ChartedSpace K M] [IsManifold I 1 M]
  [BoundarylessManifold I M]

/-- A positive return of a local integral curve extends to a periodic integral
curve on all real times. The original curve is only required in neighborhoods
of the points of the closed segment `[0,T]`. -/
theorem exists_periodic_integral_curve {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I M)))
    {γ : ℝ → M} {T : ℝ} (hT : 0 < T) (hγ : ∀ r ∈ Icc 0 T, IsMIntegralCurveAt γ v r)
    (returns : γ T = γ 0) : ∃ η : ℝ → M, η 0 = γ 0 ∧ Periodic η T ∧ IsMIntegralCurve η v := by
  have hz := hγ 0 ⟨le_rfl, hT.le⟩
  have he := hγ T ⟨hT.le, le_rfl⟩
  have shifted : IsMIntegralCurveAt (γ ∘ (· + T)) v 0 := by simpa using he.comp_add T
  have seam := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless (hv _) shifted hz
    (by simpa using returns)
  let Sol (f : ℝ → M) (t : ℝ) := IsMIntegralCurveAt f v t
  have liftEq {f g : ℝ → M} {t : ℝ} (h : g =ᶠ[𝓝 t] f) (hf : Sol f t) : Sol g t := by
    filter_upwards [h.eventuallyEq_nhds, hf] with s hs hd
    exact (hs.eq_of_nhds ▸ hd).congr_of_eventuallyEq_abuse hs
  obtain ⟨η, z, period, all⟩ := periodic_extension Sol liftEq (fun hc => hc.comp_add) hT
    (fun r hr => hγ r ⟨hr.1, hr.2.le⟩) seam
  exact ⟨η, z, period, isMIntegralCurve_iff_isMIntegralCurveAt.mpr all⟩

end Taghavi.ReturnExtension
