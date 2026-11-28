module

public import Taghavi.AtlasTransport
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! # Cotangent coordinates in the standard dual tangent bundle atlas -/

@[expose] public section
noncomputable section
namespace Taghavi.Cotangent
open Bundle Set
open scoped Manifold Bundle Topology

variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
variable (I : ModelWithCorners ℝ E K) [TopologicalSpace M] [ChartedSpace K M] [IsManifold I 1 M]

/-- Momentum coordinates from Mathlib's trivialization of the continuous dual tangent bundle. -/
def chartMomentum (x : M) (y : BundleSpace I M) : E →L[ℝ] ℝ :=
  (trivializationAt (E →L[ℝ] ℝ) (Fiber I : M → Type _) x y).2

/-- The position and momentum maps together are the extended chart of the total space. -/
theorem extChartAt_eq_coordinates (a : BundleSpace I M) :
    (extChartAt (BundleModel I) a : BundleSpace I M → Phase E) =
      coordinates (extChartAt I a.1) (chartMomentum I a.1) := by
  change ⇑(extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) a) = _
  rw [FiberBundle.extChartAt]
  rfl

/-- In a base chart, the standard dual trivialization transforms a covector by the
inverse of the base derivative. Hence its composition with the base derivative
is precisely the given covector. -/
theorem chartMomentum_comp_mfderiv {x : M} {y : BundleSpace I M}
    (hy : y.1 ∈ (chartAt K x).source) :
    (chartMomentum I x y).comp (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y.1) = y.2 := by
  let e := trivializationAt E (TangentSpace I) x
  have he : y.1 ∈ e.baseSet := hy
  have scalar : (trivializationAt ℝ (Bundle.Trivial M ℝ) x).continuousLinearMapAt ℝ y.1 =
      ContinuousLinearMap.id ℝ ℝ := Bundle.Trivial.continuousLinearMapAt_trivialization ..
  change (((trivializationAt ℝ (Bundle.Trivial M ℝ) x).continuousLinearMapAt ℝ y.1).comp
    (y.2.comp (e.symmL ℝ y.1))).comp _ = _
  rw [scalar, ContinuousLinearMap.id_comp, ← TangentBundle.continuousLinearMapAt_trivializationAt hy]
  ext v
  change y.2 (e.symmL ℝ y.1 (e.continuousLinearMapAt ℝ y.1 v)) = y.2 v
  rw [e.symmL_continuousLinearMapAt he]

/-- On a smooth manifold, the distinguished position chart and the dual bundle
trivialization meet all the coordinate requirements of the Liouville transport theorem. -/
theorem cotangentCoordinatesAt_chart [IsManifold I (1 + 1) M] (x : M) (y : BundleSpace I M)
    (hy : y.1 ∈ (chartAt K x).source) :
    CotangentCoordinatesAt (extChartAt I x) (chartMomentum I x) y := by
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt (E →L[ℝ] ℝ) (Fiber I : M → Type _) x
  have he : y ∈ e.source := by
    change y.1 ∈ (trivializationAt E (TangentSpace I) x).baseSet ∩
      (trivializationAt ℝ (Bundle.Trivial M ℝ) x).baseSet
    exact ⟨hy, mem_univ _⟩
  have base := mdifferentiableAt_extChartAt (I := I) hy
  have de := ((e.contMDiffOn (IB := I) (n := 1)).contMDiffAt
    (e.open_source.mem_nhds he)).mdifferentiableAt (by decide)
  exact ⟨base, chartMomentum_comp_mfderiv I hy,
    (base.comp y (Bundle.mdifferentiableAt_proj _)).prodMk_space (mdifferentiableAt_snd.comp y de)⟩

/-- The coordinate representative of an actual manifold flow in a fixed chart. -/
def chartFlow (a : BundleSpace I M) (flow : ℝ → BundleSpace I M → BundleSpace I M)
    (u : ℝ × Phase E) : Phase E :=
  let c := extChartAt (BundleModel I) a
  c (flow u.1 (c.symm u.2))

/-- An actual time map transports the intrinsic form if its standard chart expression
obeys Hamilton's equations and the variational equation on the given segment.
All chart compatibility, including the required germ identities, follows from the atlas. -/
theorem flowPullback_of_standard_chart_segment [IsManifold I (1 + 1) M]
    (H : BundleSpace I M → ℝ) (flow : ℝ → BundleSpace I M → BundleSpace I M)
    (a z : BundleSpace I M) {T : ℝ} (hT : 0 ≤ T)
    (start : z ∈ (extChartAt (BundleModel I) a).source)
    (finish : flow T z ∈ (extChartAt (BundleModel I) a).source)
    (df : MDifferentiableAt (BundleModel I) (BundleModel I) (flow T) z)
    {X : Phase E → Phase E} {U : Set (Phase E)} (hU : IsOpen U)
    (ham : ∀ y ∈ U, HasFDerivAt (H ∘ (extChartAt (BundleModel I) a).symm) (omega (X y)) y)
    (hom : ∀ y ∈ U, ∀ r : ℝ, 0 < r →
      (H ∘ (extChartAt (BundleModel I) a).symm) (y.1, r • y.2) =
      (H ∘ (extChartAt (BundleModel I) a).symm) y)
    (seg : VariationalSegment U X (chartFlow I a flow) (extChartAt (BundleModel I) a z) T) :
    FlowPullbackAt I H (flow T) T z := by
  let c := extChartAt (BundleModel I) a
  have base_mem {y : BundleSpace I M} (hy : y ∈ c.source) : y.1 ∈ (chartAt K a.1).source := by
    change y ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) a).source at hy
    rw [FiberBundle.extChartAt] at hy
    have domain := hy.1
    change y.1 ∈ (trivializationAt E (TangentSpace I) a.1).baseSet ∩
      (trivializationAt ℝ (Bundle.Trivial M ℝ) a.1).baseSet at domain
    exact domain.1
  have inverse {y : BundleSpace I M} (hy : y ∈ c.source) :
      (fun v => c.symm (c v)) =ᶠ[𝓝 y] id := by
    filter_upwards [(isOpen_extChartAt_source (I := BundleModel I) a).mem_nhds hy] with v hv
    exact c.left_inv hv
  have charts := extChartAt_eq_coordinates I a
  apply flowPullback_of_cotangent_segment (cotangentCoordinatesAt_chart I _ _ (base_mem start))
    (cotangentCoordinatesAt_chart I _ _ (base_mem finish)) df hU ham hom (chartFlow I a flow) hT
  · exact (congrArg (fun u => VariationalSegment U X (chartFlow I a flow) u T)
      (congrFun charts z)).mp seg
  · rw [← charts]
    filter_upwards [inverse start] with v hv
    exact congrArg (fun u => c (flow T u)) hv.symm
  · rw [← charts]
    exact ((inverse start).fun_comp H).symm
  · rw [← charts]
    exact ((inverse finish).fun_comp H).symm

/-- The intrinsic Liouville transport identity along a finite orbit crossing any number
of standard cotangent charts. A cover by chart neighborhoods on the actual time interval
and Hamiltonian variational equations for their time segments suffice. -/
theorem flowPullback_of_hamiltonian_atlas [IsManifold I (1 + 1) M] {ι : Type*}
    (H : BundleSpace I M → ℝ) (flow : ℝ → BundleSpace I M → BundleSpace I M)
    (z : BundleSpace I M) {T : ℝ} (hT : 0 ≤ T)
    (cover : ι → Set (Icc 0 T)) (openCover : ∀ j, IsOpen (cover j)) (covers : univ ⊆ ⋃ j, cover j)
    (start : flow 0 =ᶠ[𝓝 z] id)
    (law : ∀ a b : Icc 0 T, a ≤ b → flow b =ᶠ[𝓝 z] flow (b - a) ∘ flow a)
    (dH : ∀ a : Icc 0 T, MDifferentiableAt (BundleModel I) 𝓘(ℝ, ℝ) H (flow a z))
    (df : ∀ a b : Icc 0 T, a ≤ b →
      MDifferentiableAt (BundleModel I) (BundleModel I) (flow (b - a)) (flow a z))
    (center : ι → BundleSpace I M) (U : ι → Set (Phase E)) (X : ι → Phase E → Phase E)
    (hU : ∀ j, IsOpen (U j))
    (inside : ∀ j a, a ∈ cover j → flow a z ∈ (extChartAt (BundleModel I) (center j)).source)
    (ham : ∀ j y, y ∈ U j →
      HasFDerivAt (H ∘ (extChartAt (BundleModel I) (center j)).symm) (omega (X j y)) y)
    (hom : ∀ j y, y ∈ U j → ∀ r : ℝ, 0 < r →
      (H ∘ (extChartAt (BundleModel I) (center j)).symm) (y.1, r • y.2) =
      (H ∘ (extChartAt (BundleModel I) (center j)).symm) y)
    (segments : ∀ j (a b : Icc 0 T), a ≤ b → Icc a b ⊆ cover j →
      Nonempty (VariationalSegment (U j) (X j) (chartFlow I (center j) flow)
        (extChartAt (BundleModel I) (center j) (flow a z)) (b - a))) :
    FlowPullbackAt I H (flow T) T z := by
  apply flowPullback_of_open_time_cover hT flow cover openCover covers start law dH
  intro j a b hab sub
  obtain ⟨seg⟩ := segments j a b hab sub
  have endInChart : flow (b - a) (flow a z) ∈ (extChartAt (BundleModel I) (center j)).source := by
    have eq : flow b z = flow (b - a) (flow a z) := (law a b hab).self_of_nhds
    exact eq ▸ inside j b (sub (right_mem_Icc.mpr hab))
  exact flowPullback_of_standard_chart_segment I H flow (center j) (flow a z)
    (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab)) (inside j a (sub (left_mem_Icc.mpr hab)))
    endInChart (df a b hab) (hU j) (ham j) (hom j) seg

end Taghavi.Cotangent
