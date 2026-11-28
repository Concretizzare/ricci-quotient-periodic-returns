module

public import Taghavi.CotangentChart
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The variational equation of a jointly twice differentiable flow -/

@[expose] public section
noncomputable section
namespace Taghavi.Cotangent
open Filter Set
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Differentiate the ordinary flow equation with respect to its initial data.
The ordinary equation is required on a neighborhood of the initial point at the
given time. Joint C² regularity supplies equality of the two mixed derivatives. -/
theorem hasDerivAt_spatialVariation {flow : ℝ × V → V} {X : V → V} {t : ℝ} {z : V}
    {L : V →L[ℝ] V} (smooth : ContDiffAt ℝ 2 flow (t, z))
    (field : HasFDerivAt X L (flow (t, z)))
    (ode : ∀ᶠ y in 𝓝 z, HasDerivAt (fun u => flow (u, y)) (X (flow (t, y))) t)
    (w : V) : HasDerivAt (fun u => fderiv ℝ flow (u, z) (0, w))
      (L (fderiv ℝ flow (t, z) (0, w))) t := by
  let D := fderiv ℝ (fderiv ℝ flow) (t, z)
  have dD : DifferentiableAt ℝ (fderiv ℝ flow) (t, z) :=
    (smooth.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have evalD (v : ℝ × V) : HasFDerivAt (fun p => fderiv ℝ flow p v)
      ((ContinuousLinearMap.apply ℝ V v).comp D) (t, z) :=
    (ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp (t, z) dD.hasFDerivAt
  have slice := (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z)
  have timeSlice (v : V) := (hasDerivAt_id' t).prodMk (hasDerivAt_const t v)
  have same : (fun y => fderiv ℝ flow (t, y) (1, 0)) =ᶠ[𝓝 z] fun y => X (flow (t, y)) := by
    have cont : ContinuousAt (fun y : V => (t, y)) z := continuousAt_const.prodMk continuousAt_id
    filter_upwards [cont (smooth.eventually (by simp)), ode] with y hy hyode
    change ContDiffAt ℝ 2 flow (t, y) at hy
    exact ((hy.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t (timeSlice y)).unique hyode
  have ds := (evalD (1, 0)).comp z slice
  have dX := field.comp z ((smooth.differentiableAt two_ne_zero).hasFDerivAt.comp z slice)
  have mixed : D (0, w) (1, 0) = L (fderiv ℝ flow (t, z) (0, w)) :=
    congrArg (fun (A : V →L[ℝ] V) => A w) (ds.unique (dX.congr_of_eventuallyEq same))
  have swap : D (1, 0) (0, w) = D (0, w) (1, 0) :=
    smooth.isSymmSndFDerivAt (by simp) (1, 0) (0, w)
  rw [← mixed, ← swap]
  exact (evalD (0, w)).comp_hasDerivAt t (timeSlice z)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Construct all spatial, temporal, and variational derivatives of a finite segment
from the ordinary flow equation on neighboring initial points and joint C² regularity
of the flow along the chosen trajectory. -/
def variationalSegment_of_contDiffAt {U : Set (Phase E)} {X : Phase E → Phase E}
    {flow : ℝ × Phase E → Phase E} {z : Phase E} {T : ℝ} (hT : 0 ≤ T)
    (initial : (fun y => flow (0, y)) =ᶠ[𝓝 z] id)
    (nearby : ∀ᶠ y in 𝓝 z, ∀ s ∈ Icc 0 T,
      flow (s, y) ∈ U ∧ HasDerivAt (fun u => flow (u, y)) (X (flow (s, y))) s)
    (smooth : ∀ s ∈ Icc 0 T, ContDiffAt ℝ 2 flow (s, z))
    (field : ∀ s ∈ Icc 0 T, DifferentiableAt ℝ X (flow (s, z))) :
    VariationalSegment U X flow z T where
  J s := (fderiv ℝ flow (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ (Phase E))
  L s := fderiv ℝ X (flow (s, z))
  B := fderiv ℝ flow (T, z)
  initial := initial
  nearby := nearby
  spatial s hs := ((smooth s hs).differentiableAt two_ne_zero).hasFDerivAt.comp z
    ((hasFDerivAt_const (𝕜 := ℝ) s z).prodMk (hasFDerivAt_id z))
  field s hs := (field s hs).hasFDerivAt
  variational w s hs := hasDerivAt_spatialVariation (smooth s hs) (field s hs).hasFDerivAt
    (nearby.mono fun _ hy => (hy s hs).2) w
  joint := ((smooth T (right_mem_Icc.mpr hT)).differentiableAt two_ne_zero).hasFDerivAt

open Bundle
open scoped Manifold Bundle
variable {K M : Type*} [TopologicalSpace K] (I : ModelWithCorners ℝ E K)
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold I 1 M] [IsManifold I (1 + 1) M]

/-- The intrinsic pullback along a given C² Hamiltonian flow. The flow may leave its
initial chart. The assumptions on a chart segment are its ordinary equation near the
initial data, its joint C² regularity along the trajectory, and its initial value.
Energy conservation, the linearized ODE, and the one-form identity are derived. -/
theorem flowPullback_of_c2_hamiltonian_atlas {ι : Type*}
    (H : BundleSpace I M → ℝ) (flow : ℝ → BundleSpace I M → BundleSpace I M)
    (z : BundleSpace I M) {T : ℝ} (hT : 0 ≤ T)
    (cover : ι → Set (Icc 0 T)) (openCover : ∀ j, IsOpen (cover j)) (covers : univ ⊆ ⋃ j, cover j)
    (start : flow 0 =ᶠ[𝓝 z] id)
    (law : ∀ a b : Icc 0 T, a ≤ b → flow b =ᶠ[𝓝 z] flow (b - a) ∘ flow a)
    (dH : ∀ a : Icc 0 T, MDifferentiableAt (BundleModel I) 𝓘(ℝ, ℝ) H (flow a z))
    (df : ∀ a b : Icc 0 T, a ≤ b →
      MDifferentiableAt (BundleModel I) (BundleModel I) (flow (b - a)) (flow a z))
    (center : ι → BundleSpace I M) (U : ι → Set (Phase E)) (X : ι → Phase E → Phase E)
    (hU : ∀ j, IsOpen (U j)) (dX : ∀ j, DifferentiableOn ℝ (X j) (U j))
    (inside : ∀ j a, a ∈ cover j → flow a z ∈ (extChartAt (BundleModel I) (center j)).source)
    (ham : ∀ j y, y ∈ U j →
      HasFDerivAt (H ∘ (extChartAt (BundleModel I) (center j)).symm) (omega (X j y)) y)
    (hom : ∀ j y, y ∈ U j → ∀ r : ℝ, 0 < r →
      (H ∘ (extChartAt (BundleModel I) (center j)).symm) (y.1, r • y.2) =
      (H ∘ (extChartAt (BundleModel I) (center j)).symm) y)
    (segments : ∀ j (a b : Icc 0 T), a ≤ b → Icc a b ⊆ cover j →
      let φ := chartFlow I (center j) flow
      let x := extChartAt (BundleModel I) (center j) (flow a z)
      ((fun y => φ (0, y)) =ᶠ[𝓝 x] id) ∧
      (∀ᶠ y in 𝓝 x, ∀ s ∈ Icc 0 ((b : ℝ) - a),
        φ (s, y) ∈ U j ∧ HasDerivAt (fun u => φ (u, y)) (X j (φ (s, y))) s) ∧
      (∀ s ∈ Icc 0 ((b : ℝ) - a), ContDiffAt ℝ 2 φ (s, x))) :
    FlowPullbackAt I H (flow T) T z := by
  apply flowPullback_of_hamiltonian_atlas I H flow z hT cover openCover covers start law dH df
    center U X hU inside ham hom
  intro j a b hab sub
  obtain ⟨initial, nearby, smooth⟩ := segments j a b hab sub
  exact ⟨variationalSegment_of_contDiffAt (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab))
    initial nearby smooth (fun s hs =>
      let mem := (nearby.self_of_nhds s hs).1
      (dX j _ mem).differentiableAt ((hU j).mem_nhds mem))⟩

end Taghavi.Cotangent
