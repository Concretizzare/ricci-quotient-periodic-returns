module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The Ricci contraction of the Levi-Civita curvature

The curvature convention is `R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`.
We identify a fiber tensor by this formula on smooth local vector fields. The
Ricci form is the basis-independent trace of `w ↦ R(w,u)v`.
-/

@[expose] public section
noncomputable section

namespace Taghavi.RicciTensor

open Bundle FiberBundle VectorField
open scoped Manifold ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The curvature commutator of Mathlib's Levi-Civita connection on vector fields. -/
def commutator (X Y Z : ∀ x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  let cov := CovariantDerivative.leviCivitaConnection I M
  cov (fun y => cov Z y (Y y)) x (X x) - cov (fun y => cov Z y (X y)) x (Y x)
    - cov Z x (mlieBracket I X Y x)

theorem commutator_swap (X Y Z : ∀ x : M, TangentSpace I x) (x : M) :
    commutator I X Y Z x = -commutator I Y X Z x := by
  simp only [commutator]
  rw [mlieBracket_swap_apply (V := X) (W := Y)]
  simp only [map_neg]
  abel

/-- For contraction, the argument order is `A u v w = R(w,u)v`. -/
abbrev Operator (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V

/-- Tensorial realization of the curvature commutator on locally smooth fields. -/
def Represents (A : ∀ x : M, Operator (TangentSpace I x)) : Prop :=
  ∀ (x : M) (X Y Z : ∀ y : M, TangentSpace I y),
    CMDiffAt ∞ (T% X) x → CMDiffAt ∞ (T% Y) x → CMDiffAt ∞ (T% Z) x →
    A x (Y x) (Z x) (X x) = commutator I X Y Z x

/-- Local extensions determine all the values of the curvature operator. -/
theorem apply_eq_commutator {A : ∀ x : M, Operator (TangentSpace I x)}
    (h : Represents I A) (x : M) (a b c : TangentSpace I x) :
    A x b c a = commutator I (extend E a) (extend E b) (extend E c) x := by
  simpa only [extend_apply_self] using h x _ _ _ (contMDiffAt_extend _ _ a)
    (contMDiffAt_extend _ _ b) (contMDiffAt_extend _ _ c)

theorem represents_unique {A B : ∀ x : M, Operator (TangentSpace I x)}
    (hA : Represents I A) (hB : Represents I B) : A = B := by
  funext x
  ext b c a
  exact (apply_eq_commutator I hA x a b c).trans (apply_eq_commutator I hB x a b c).symm

/-- Exchanging the two curvature directions changes the sign. -/
theorem operator_swap {A : ∀ x : M, Operator (TangentSpace I x)}
    (h : Represents I A) (x : M) (a b c : TangentSpace I x) :
    A x b c a = -A x a c b := by
  rw [apply_eq_commutator I h x a b c, apply_eq_commutator I h x b a c]
  exact commutator_swap I _ _ _ x

/-- The Ricci bilinear form contracts the endomorphism index by its linear trace. -/
def ricci {V : Type*} [AddCommGroup V] [Module ℝ V] (A : Operator V) :
    LinearMap.BilinForm ℝ V := A.compr₂ (LinearMap.trace ℝ V)

/-- The pair-interchange symmetry for the metric curvature tensor. -/
def PairInterchange {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : Operator V) : Prop :=
  ∀ a b c d : V, ⟪d, A b c a⟫ = ⟪b, A d a c⟫

/-- Two algebraic curvature symmetries identify the individual diagonal terms
of the two Ricci contractions. Multilinearity is unnecessary for this step. -/
private theorem diagonal_swap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : V → V → V → V)
    (skew : ∀ a b c, R a b c = -R b a c)
    (pairs : ∀ a b c d, ⟪d, R a b c⟫ = ⟪b, R c d a⟫) (w u v : V) :
    ⟪w, R w u v⟫ = ⟪w, R w v u⟫ := by
  rw [pairs w u v w, skew v w w, inner_neg_right,
    pairs w v w u, pairs w v u w, skew u w w, inner_neg_right]

/-- The contraction is symmetric by the pair-interchange law and the skew
symmetry of the Levi-Civita commutator. -/
theorem ricci_isSymm {A : ∀ x : M, Operator (TangentSpace I x)}
    (h : Represents I A) (x : M) (pairs : PairInterchange (A x)) :
    (ricci (A x)).IsSymm := by
  let basis := stdOrthonormalBasis ℝ (TangentSpace I x)
  constructor
  intro u v
  change LinearMap.trace ℝ _ (A x u v) = LinearMap.trace ℝ _ (A x v u)
  rw [LinearMap.trace_eq_sum_inner _ basis, LinearMap.trace_eq_sum_inner _ basis]
  apply Finset.sum_congr rfl
  intro i _
  let w := basis i
  change ⟪w, A x u v w⟫ = ⟪w, A x v u w⟫
  exact diagonal_swap (fun a b c => A x b c a) (operator_swap I h x) pairs w u v

/-- Compute the curvature coefficients in a frame from the Levi-Civita commutator,
then extend multilinearly. This construction has no input curvature tensor. -/
def operatorInFrame {ι : Type*} (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) :
    Operator (TangentSpace I x) :=
  b.constr ℝ fun j => b.constr ℝ fun k => b.constr ℝ fun i =>
    commutator I (extend E (b i)) (extend E (b j)) (extend E (b k)) x

/-- Every frame computation recovers the intrinsic operator whenever the
Levi-Civita commutator is realized tensorially on local fields. -/
theorem operatorInFrame_eq {A : ∀ x : M, Operator (TangentSpace I x)}
    (h : Represents I A) {ι : Type*} (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) :
    operatorInFrame I x b = A x := by
  apply b.ext
  intro j
  apply b.ext
  intro k
  apply b.ext
  intro i
  simpa only [operatorInFrame, Module.Basis.constr_basis] using
    (apply_eq_commutator I h x (b i) (b j) (b k)).symm

/-- Ricci computed in a standard orthonormal frame from the metric alone. -/
def metricRicci (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  ricci (operatorInFrame I x (stdOrthonormalBasis ℝ (TangentSpace I x)).toBasis)

/-- The usual pair-exchange identity tested directly on commutators of local
extensions. This condition mentions only the metric and its Levi-Civita connection. -/
def PairInterchangeAt (x : M) : Prop :=
  let R (a b c : TangentSpace I x) := commutator I (extend E a) (extend E b) (extend E c) x
  ∀ a b c d : TangentSpace I x, ⟪d, R a b c⟫ = ⟪b, R c d a⟫

/-- Pair interchange for local curvature commutators implies symmetry of the
computed Ricci form, without taking a tensorial realization as an input. -/
theorem metricRicci_isSymm (x : M) (pairs : PairInterchangeAt I x) :
    (metricRicci I x).IsSymm := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  apply (LinearMap.BilinForm.isSymm_iff_basis b.toBasis).2
  intro j k
  change LinearMap.trace ℝ _ (operatorInFrame I x b.toBasis (b.toBasis j) (b.toBasis k)) =
    LinearMap.trace ℝ _ (operatorInFrame I x b.toBasis (b.toBasis k) (b.toBasis j))
  rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪b i, operatorInFrame I x b.toBasis (b.toBasis j) (b.toBasis k) (b.toBasis i)⟫ =
    ⟪b i, operatorInFrame I x b.toBasis (b.toBasis k) (b.toBasis j) (b.toBasis i)⟫
  simp only [operatorInFrame, Module.Basis.constr_basis]
  exact diagonal_swap (fun a c d => commutator I (extend E a) (extend E c) (extend E d) x)
    (fun _ _ _ => commutator_swap I _ _ _ x) pairs (b i) (b j) (b k)

/-- Agreement of the computed form with the invariant trace of any tensorial
realization of the Levi-Civita commutator. -/
theorem metricRicci_eq {A : ∀ x : M, Operator (TangentSpace I x)}
    (h : Represents I A) (x : M) : metricRicci I x = ricci (A x) := by
  rw [metricRicci, operatorInFrame_eq I h]

/-- In any orthonormal frame the Ricci tensor on smooth fields is the sum of
the diagonal coefficients of the iterated covariant-derivative commutator. -/
theorem metricRicci_apply_eq_sum {A : ∀ x : M, Operator (TangentSpace I x)}
    (h : Represents I A) {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (U V : ∀ y : M, TangentSpace I y)
    (hU : CMDiffAt ∞ (T% U) x) (hV : CMDiffAt ∞ (T% V) x) :
    metricRicci I x (U x) (V x) = ∑ i, ⟪b i, commutator I (extend E (b i)) U V x⟫ := by
  rw [metricRicci_eq I h]
  change LinearMap.trace ℝ _ (A x (U x) (V x)) = _
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (inner ℝ (b i))
  simpa only [extend_apply_self] using h x (extend E (b i)) U V (contMDiffAt_extend _ _ _) hU hV

end Taghavi.RicciTensor
