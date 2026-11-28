module

public import Taghavi.CanonicalRayleigh
public import Taghavi.RicciChartConnection

/-! # Ricci quotient and canonical periodic flows on a connected base

The first corollary uses the explicit curvature formula in coordinates.
The second uses the trace of the Levi-Civita commutator. The identification
of the two Ricci forms and their symmetry are theorems.
-/

@[expose] public section
noncomputable section
namespace Taghavi
open Bundle Filter Cotangent Musical
open scoped Manifold Bundle Topology ContDiff RealInnerProductSpace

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
  [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] [PreconnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  {D : Set (ℝ × BundleSpace I M)} {φ : ℝ → BundleSpace I M → BundleSpace I M}

private theorem rayleigh_rigidity (A : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x))
    (symm : ∀ x, (A x).IsSymm)
    (F : IsCanonicalFlow I {p | p.2 ≠ 0} D (hamiltonian I A) φ)
    (orbits : ∀ y : BundleSpace I M, y.2 ≠ 0 →
      (∃ t : ℝ, 0 < t ∧ (t, y) ∈ D ∧ φ t y = y) ∨ (∀ t : ℝ, (t, y) ∈ D → φ t y = y)) :
    ∃ c : ℝ, ∀ x, A x = c • innerₗ (TangentSpace I x) := by
  rcases subsingleton_or_nontrivial E with h | h
  · refine ⟨0, fun x => ?_⟩
    ext u v
    have hu : u = 0 := @Subsingleton.elim (TangentSpace I x) h u 0
    simp [hu]
  · have : ∀ x : M, Nontrivial (TangentSpace I x) := fun _ => h
    have : T2Space (TangentBundle I M) := totalSpace_t2
    have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by norm_num)
    exact proportional_of_canonical_periodic_flow I A symm F orbits

/-- A canonical periodic-or-stationary flow for the coordinate curvature quotient
forces its computed Ricci form to equal one constant multiple of the metric. -/
theorem coordinateRicci_rigidity_of_canonical_flow
    (F : IsCanonicalFlow I {p | p.2 ≠ 0} D (hamiltonian I (RicciCoordinates.coordinateRicci I)) φ)
    (orbits : ∀ y : BundleSpace I M, y.2 ≠ 0 →
      (∃ t : ℝ, 0 < t ∧ (t, y) ∈ D ∧ φ t y = y) ∨ (∀ t : ℝ, (t, y) ∈ D → φ t y = y)) :
    ∃ c : ℝ, ∀ x : M, RicciCoordinates.coordinateRicci I x = c • innerₗ (TangentSpace I x) :=
  rayleigh_rigidity I _ (RicciCoordinates.coordinateRicci_isSymm I) F orbits

/-- A smooth canonical flow of the intrinsic Ricci quotient on the punctured
cotangent bundle can have every orbit periodic or stationary only for an Einstein
metric. Connectedness of the base makes the proportionality constant global. -/
theorem metricRicci_rigidity_of_canonical_flow
    (F : IsCanonicalFlow I {p | p.2 ≠ 0} D (hamiltonian I (RicciTensor.metricRicci I)) φ)
    (orbits : ∀ y : BundleSpace I M, y.2 ≠ 0 →
      (∃ t : ℝ, 0 < t ∧ (t, y) ∈ D ∧ φ t y = y) ∨ (∀ t : ℝ, (t, y) ∈ D → φ t y = y)) :
    ∃ c : ℝ, ∀ x : M, RicciTensor.metricRicci I x = c • innerₗ (TangentSpace I x) :=
  rayleigh_rigidity I _ (RicciCoordinates.leviCivitaRicci_isSymm I) F orbits

end Taghavi
