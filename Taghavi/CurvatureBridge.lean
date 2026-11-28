import Taghavi.RicciSmooth
import Taghavi.EinsteinVectors
import DifferentialGeometry.Geometry.Metric.UniversalCover.Curvature

/-! Comparison of the intrinsic Ricci construction with the curvature library. -/

noncomputable section

namespace Taghavi.CurvatureBridge

open Bundle Manifold FiberBundle
open scoped Bundle Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem metricField :
    ∃ g : SmoothRiemannianMetric I M, ∀ (x : M) (v w : TangentSpace I x),
      g.inner x v w = inner ℝ v w := by
  obtain ⟨field, smooth, agree⟩ :=
    (inferInstance : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)).exists_contMDiff
  let base := (inferInstance : RiemannianBundle (TangentSpace I : M → Type _)).g
  have same (x : M) (v w : TangentSpace I x) : field x v w = base.inner x v w :=
    (agree x v w).symm
  refine ⟨⟨field, ?_, ?_, ?_, smooth⟩, fun x v w => (agree x v w).symm⟩
  · intro x v w
    rw [same, same, base.symm]
  · intro x v hv
    rw [same]
    exact base.pos x v hv
  · intro x
    simp only [same]
    exact base.isVonNBounded x

variable [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]

private theorem connection_eq (g : SmoothRiemannianMetric I M)
    (hinner : ∀ (x : M) (v w : TangentSpace I x), g.inner x v w = inner ℝ v w)
    {Y : ∀ x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) :
    (LeviCivita g) Y x v = (CovariantDerivative.leviCivitaConnection I M) Y x v := by
  let cov := CovariantDerivative.leviCivitaConnection I M
  symm
  refine LeviCivita_unique g cov (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I) ?_ hY v
  intro U V y hU hV _ w
  have hm := CovariantDerivative.IsMetricCompatible.mvfderiv_inner_eq
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I) (extend E w) hU hV
  simp only [extend_apply_self] at hm
  change mvfderiv I (fun b => g.inner b (U b) (V b)) y w =
    g.inner y (cov U y w) (V y) + g.inner y (U y) (cov V y w)
  simpa only [hinner, cov] using hm

private theorem curvature_eq (g : SmoothRiemannianMetric I M)
    (hinner : ∀ (x : M) (v w : TangentSpace I x), g.inner x v w = inner ℝ v w)
    (x : M) (a b c : TangentSpace I x) :
    riemannOp (LeviCivita g) x a b c = RicciSmooth.curvature I x b c a := by
  let X := smoothExtensionTangent (I := I) x a
  let Y := smoothExtensionTangent (I := I) x b
  let Z := smoothExtensionTangent (I := I) x c
  have hX : CMDiff ∞ (T% X) := smoothExtensionTangent_contMDiff x a
  have hY : CMDiff ∞ (T% Y) := smoothExtensionTangent_contMDiff x b
  have hZ : CMDiff ∞ (T% Z) := smoothExtensionTangent_contMDiff x c
  have hxy : ∀ (W : ∀ q : M, TangentSpace I q) {U : ∀ q : M, TangentSpace I q},
      CMDiff ∞ (T% U) → covApply (LeviCivita g) W U = RicciIntrinsic.nabla I W U := by
    intro W U hU
    funext q
    exact connection_eq g hinner ((hU q).mdifferentiableAt (by simp)) (W q)
  letI : CovariantDerivative.ContMDiffCovariantDerivative (LeviCivita g) ∞ :=
    LeviCivita_isContMDiff g
  rw [← smoothExtensionTangent_eq x a, ← smoothExtensionTangent_eq x b,
    ← smoothExtensionTangent_eq x c]
  change riemannOp (LeviCivita g) x (X x) (Y x) (Z x) = _
  rw [riemannOp_apply_smooth (LeviCivita g) hX hY hZ,
    RicciSmooth.represents I x X Y Z (hX x) (hY x) (hZ x)]
  unfold riemannSec RicciTensor.commutator
  rw [hxy Y hZ, hxy X hZ]
  rw [connection_eq g hinner ((RicciSmooth.smoothConnection I (hY x) (hZ x)).mdifferentiableAt (by simp)),
    connection_eq g hinner ((RicciSmooth.smoothConnection I (hX x) (hZ x)).mdifferentiableAt (by simp)),
    connection_eq g hinner ((hZ x).mdifferentiableAt (by simp))]
  rfl

/-- A dimension-three Einstein metric gives the same space-form curvature in both libraries. -/
theorem exists_spaceFormMetric (hdim : Module.finrank ℝ E = 3) (c : ℝ)
    (hE : ∀ x : M, RicciTensor.metricRicci I x = c • innerₗ (TangentSpace I x)) :
    ∃ g : SmoothRiemannianMetric I M, ∀ (x : M) (a b k d : TangentSpace I x),
      metricRm04StandardAt g x a b k d =
        c / 2 * (g.inner x b k * g.inner x a d - g.inner x a k * g.inner x b d) := by
  obtain ⟨g, hinner⟩ := metricField (I := I) (M := M)
  refine ⟨g, ?_⟩
  intro x a b k d
  rw [rm04_eq_inner_riem]
  rw [curvature_eq g hinner, hinner, RicciTensor.apply_eq_commutator I (RicciSmooth.represents I)]
  simp only [hinner]
  rw [EinsteinVectors.commutator_of_einstein_dim3_vectors I hdim x c (hE x)]
  ring

end Taghavi.CurvatureBridge
