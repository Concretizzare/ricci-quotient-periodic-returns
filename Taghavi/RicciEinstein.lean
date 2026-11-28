module

public import Taghavi.RicciSmooth
public import Taghavi.SymplecticChart

/-! # Rigidity for the true Ricci tensor, with no regularity hypothesis

`RicciSmooth.contMDiff_metricRicci` proves that `metricRicci` is a `C^∞` section of the
bundle of bilinear forms. The last regularity hypothesis of
`SymplecticChart.metricRicci_rigidity_of_C3_ricci` is therefore discharged. -/

@[expose] public section
noncomputable section
namespace Taghavi.RicciEinstein
open Bundle Cotangent
open scoped Manifold ContDiff

variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
  (I : ModelWithCorners ℝ E K) [TopologicalSpace M] [ChartedSpace K M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E] [I.Boundaryless]
  [T2Space M] [PreconnectedSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-- **Rigidity, unconditional on regularity.** On a connected Hausdorff smooth
Riemannian manifold without boundary, if every trajectory of the canonical
Hamiltonian field of the Ricci quotient `H(ξ) = Ric(ξ♯, ξ♯)/|ξ♯|²` on the punctured
cotangent bundle is stationary or returns, then the metric is Einstein. -/
theorem metricRicci_rigidity
    (orbits : ∀ y : FieldRigidity.punctured I (M := M),
      SymplecticChart.ricciField I (y : BundleSpace I M) = 0 ∨
      FieldRigidity.Returns I (FieldRigidity.punctured I)
        (fun z => SymplecticChart.ricciField I (z : BundleSpace I M)) y) :
    ∃ c : ℝ, ∀ x : M, RicciTensor.metricRicci I x = c • innerₗ (TangentSpace I x) :=
  SymplecticChart.metricRicci_rigidity_of_C3_ricci I
    ((RicciSmooth.contMDiff_metricRicci I).of_le (by norm_cast)) orbits

end Taghavi.RicciEinstein
