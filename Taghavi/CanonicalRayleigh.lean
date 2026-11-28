module

public import Taghavi.CanonicalFlow
public import Taghavi.Musical

/-! # Canonical dynamics of the Rayleigh quotient of a symmetric tensor -/

@[expose] public section
noncomputable section
namespace Taghavi.Musical
open Bundle Cotangent InnerProductSpace
open scoped Manifold Bundle Topology

variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
  (I : ModelWithCorners ℝ E K) [TopologicalSpace M] [ChartedSpace K M] [IsManifold I 1 M]
  [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- The musical Rayleigh quotient is intrinsically homogeneous on nonzero covector rays. -/
theorem hamiltonian_scaleFiber (A : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x))
    (p : BundleSpace I M) (r : ℝ) (hr : 0 < r) :
    hamiltonian I A (scaleFiber I r p) = hamiltonian I A p :=
  hamiltonian_smul I A p hr.ne'

/-- On a connected base, periodic or stationary solutions of the given canonical
Rayleigh flow force the symmetric tensor to be a single constant multiple of the metric. -/
theorem proportional_of_canonical_periodic_flow
    [IsManifold I (1 + 1) M] [I.Boundaryless]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M => TangentSpace I x)]
    [T2Space (TangentBundle I M)] [PreconnectedSpace M] [∀ x : M, Nontrivial (TangentSpace I x)]
    (A : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x)) (hA : ∀ x, (A x).IsSymm)
    {D : Set (ℝ × BundleSpace I M)} {φ : ℝ → BundleSpace I M → BundleSpace I M}
    (F : IsCanonicalFlow I {p | p.2 ≠ 0} D (hamiltonian I A) φ)
    (orbits : ∀ y : BundleSpace I M, y.2 ≠ 0 →
      (∃ t : ℝ, 0 < t ∧ (t, y) ∈ D ∧ φ t y = y) ∨ (∀ t : ℝ, (t, y) ∈ D → φ t y = y)) :
    ∃ c : ℝ, ∀ x, A x = c • innerₗ (TangentSpace I x) := by
  apply (locallyConstant_iff_proportional I A hA).1
  exact locallyConstant_of_canonical_periodic_flow I F (fun p _ => hamiltonian_scaleFiber I A p) orbits

end Taghavi.Musical
