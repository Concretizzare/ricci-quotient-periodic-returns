module

public import Taghavi.ProductTransfer

/-! # The exact target of MO 473763, compact variant, for `S² × S¹` (statements only)

MathOverflow 473763 (A. Taghavi) asks for a manifold admitting no Einstein metric but admitting a
metric whose Hamiltonian `H = Ric(V,V)/|V|²` on `TM ∖ 0` has all solutions periodic or singular,
or (variant) all solutions remaining in compact sets.

This file states, with no proof and on purpose **without importing the round metric**:

* `IsEinstein I M`: the metric given by the instance is Einstein (`Ric = c g` for one `c`);
* `NoEinsteinMetric I M`: **every** smooth Riemannian metric on `M` fails to be Einstein. The
  metric is a bound variable `g`, so the quantifier ranges over all metrics, not one instance;
* `RicciCompactOrbits`: for the metric given by the instance on `S² × S¹`, every point of the
  punctured cotangent bundle lies in a compact subset of it that contains every integral curve
  through the point (on every open time interval), and some integral curve through it is global;
* `CompactVariant`: `NoEinsteinMetric` for `S² × S¹` and some smooth metric with
  `RicciCompactOrbits`.

`TaghaviReduction.compactVariant_of_noEinsteinMetric` proves `CompactVariant` from
`NoEinsteinMetric (ProdModel 2 1) S2S1` alone.
-/

@[expose] public section
noncomputable section

namespace Taghavi.TaghaviTarget
open Bundle Set Metric ProductLift ProductTransfer
open scoped Manifold ContDiff

local instance factThree : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩
local instance factTwo : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨by simp⟩

/-- `S² × S¹`, with `S² ⊆ ℝ³` and `S¹ ⊆ ℝ²`. -/
abbrev S2S1 := SphereProduct (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2))

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [FiniteDimensional ℝ E]

/-- The metric of the instance is Einstein: `Ric_x = c g_x` at every point, for one `c`. -/
def IsEinstein [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] : Prop :=
  ∃ c : ℝ, ∀ x : M, RicciTensor.metricRicci I x = c • innerₗ (TangentSpace I x)

/-- **No smooth Riemannian metric on `M` is Einstein.** The metric `g` is quantified. -/
def NoEinsteinMetric : Prop :=
  ∀ g : RiemannianBundle (fun x : M ↦ TangentSpace I x),
    ∀ _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x), ¬ IsEinstein I M

end General

/-- **All solutions remain in compact sets**, for the Ricci quotient of the metric of the
instance on `S² × S¹`, in the punctured cotangent bundle. -/
def RicciCompactOrbits [RiemannianBundle (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x)]
    [IsContMDiffRiemannianBundle (ProdModel 2 1) ∞ (Model 2 1)
      (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x)] : Prop :=
  ∀ y : Punctured (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1,
    ∃ K : Set (ProductCotangent (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1),
      IsCompact K ∧
      K ⊆ (Punctured (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1 :
        Set (ProductCotangent (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1)) ∧
      (y : ProductCotangent (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1) ∈ K ∧
      (∃ γ : ℝ → Punctured (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1,
        γ 0 = y ∧ IsMIntegralCurve γ (canonicalField
          (Musical.hamiltonian (ProdModel 2 1) (RicciTensor.metricRicci (ProdModel 2 1))))) ∧
      ∀ (γ : ℝ → Punctured (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 2)) 2 1)
        (J : Set ℝ), IsOpen J → IsPreconnected J → (0 : ℝ) ∈ J → γ 0 = y →
        (∀ t ∈ J, IsMIntegralCurveAt γ (canonicalField
          (Musical.hamiltonian (ProdModel 2 1) (RicciTensor.metricRicci (ProdModel 2 1)))) t) →
        ∀ t ∈ J, (γ t : ProductCotangent (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 2)) 2 1) ∈ K

/-- **The compact variant of MO 473763, witnessed by `S² × S¹`.** -/
def CompactVariant : Prop :=
  NoEinsteinMetric (ProdModel 2 1) S2S1 ∧
    ∃ g : RiemannianBundle (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x),
      ∃ _ : IsContMDiffRiemannianBundle (ProdModel 2 1) ∞ (Model 2 1)
        (fun x : S2S1 ↦ TangentSpace (ProdModel 2 1) x), RicciCompactOrbits

end Taghavi.TaghaviTarget
