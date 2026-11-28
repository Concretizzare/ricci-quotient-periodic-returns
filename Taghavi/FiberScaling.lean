module

public import Taghavi.CotangentChart

/-! # Fiber scaling in the standard cotangent atlas -/

@[expose] public section
noncomputable section
namespace Taghavi.Cotangent
open Bundle Set
open scoped Manifold Bundle

variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
variable (I : ModelWithCorners ℝ E K) [TopologicalSpace M] [ChartedSpace K M] [IsManifold I 1 M]

/-- Scalar multiplication in the actual cotangent fiber, leaving its base point fixed. -/
def scaleFiber (r : ℝ) (y : BundleSpace I M) : BundleSpace I M := ⟨y.1, r • y.2⟩

/-- A distinguished cotangent chart is defined over the entire fiber of every
base point in its base chart. -/
theorem mem_extChartAt_iff_base (a y : BundleSpace I M) :
    y ∈ (extChartAt (BundleModel I) a).source ↔ y.1 ∈ (chartAt K a.1).source := by
  change y ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) a).source ↔ _
  rw [FiberBundle.extChartAt]
  constructor
  · exact fun h => h.1.1
  · intro h
    let e := trivializationAt (E →L[ℝ] ℝ) (Fiber I : M → Type _) a.1
    have inTriv : y ∈ e.source := ⟨h, mem_univ _⟩
    refine ⟨inTriv, ?_, mem_univ _⟩
    change (e y).1 ∈ (extChartAt I a.1).source
    rw [e.coe_fst inTriv, extChartAt_source]
    exact h

/-- The cotangent chart commutes with multiplication in the fiber. -/
theorem extChartAt_scaleFiber (a y : BundleSpace I M) (r : ℝ) :
    extChartAt (BundleModel I) a (scaleFiber I r y) =
      ((extChartAt (BundleModel I) a y).1, r • (extChartAt (BundleModel I) a y).2) := by
  rw [extChartAt_eq_coordinates]
  apply Prod.ext
  · rfl
  · ext v
    change ((trivializationAt ℝ (Bundle.Trivial M ℝ) a.1).continuousLinearMapAt ℝ y.1)
      (r • (y.2 ((trivializationAt E (TangentSpace I) a.1).symmL ℝ y.1 v))) =
      r • ((trivializationAt ℝ (Bundle.Trivial M ℝ) a.1).continuousLinearMapAt ℝ y.1)
        (y.2 ((trivializationAt E (TangentSpace I) a.1).symmL ℝ y.1 v))
    exact map_smul _ _ _

/-- The inverse standard chart commutes with radial scaling on its target. -/
theorem extChartAt_symm_scaleFiber (a : BundleSpace I M) {x : Phase E}
    (hx : x ∈ (extChartAt (BundleModel I) a).target) (r : ℝ) :
    (extChartAt (BundleModel I) a).symm (x.1, r • x.2) =
      scaleFiber I r ((extChartAt (BundleModel I) a).symm x) := by
  let c := extChartAt (BundleModel I) a
  have source := c.map_target hx
  have scaled : scaleFiber I r (c.symm x) ∈ c.source :=
    (mem_extChartAt_iff_base I _ _).mpr ((mem_extChartAt_iff_base I _ _).mp source)
  have eq := extChartAt_scaleFiber I a (c.symm x) r
  change c (scaleFiber I r (c.symm x)) = ((c (c.symm x)).1, r • (c (c.symm x)).2) at eq
  rw [c.right_inv hx] at eq
  exact (congrArg c.symm eq).symm.trans (c.left_inv scaled)

/-- Intrinsic homogeneity on the phase domain supplies the homogeneity required in
the Hamiltonian flow charts. -/
theorem chart_homogeneous_of_scaleFiber {P : Set (BundleSpace I M)} {H : BundleSpace I M → ℝ}
    (hom : ∀ y ∈ P, ∀ r : ℝ, 0 < r → H (scaleFiber I r y) = H y)
    (a : BundleSpace I M) {U : Set (Phase E)}
    (target : U ⊆ (extChartAt (BundleModel I) a).target)
    (phase : ∀ x ∈ U, (extChartAt (BundleModel I) a).symm x ∈ P)
    (x : Phase E) (hx : x ∈ U) (r : ℝ) (hr : 0 < r) :
    (H ∘ (extChartAt (BundleModel I) a).symm) (x.1, r • x.2) =
      (H ∘ (extChartAt (BundleModel I) a).symm) x := by
  exact (congrArg H (extChartAt_symm_scaleFiber I a (target hx) r)).trans
    (hom _ (phase x hx) r hr)

end Taghavi.Cotangent
