module

public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-! # A tensoriality criterion for operations on smooth germs

Mathlib's `TensorialAt` tests all differentiable inputs. Iterated derivatives
in a curvature expression need a smoother domain. This version evaluates an
operation on germs smooth at the chosen point and yields a linear map there.
-/

@[expose] public section
noncomputable section
namespace Taghavi

open Bundle FiberBundle Module Filter
open scoped Manifold ContDiff Topology

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Type*} [AddCommGroup A] [Module ℝ A]

/-- A germ-local operation on smooth tangent fields that is linear over smooth
scalar germs, evaluated at one point. -/
structure SmoothTensorialAt (Φ : (∀ y : M, TangentSpace I y) → A) (x : M) : Prop where
  add {X Y : ∀ y : M, TangentSpace I y} :
    CMDiffAt ∞ (T% X) x → CMDiffAt ∞ (T% Y) x → Φ (X + Y) = Φ X + Φ Y
  smul {f : M → ℝ} {X : ∀ y : M, TangentSpace I y} :
    CMDiffAt ∞ f x → CMDiffAt ∞ (T% X) x → Φ (f • X) = f x • Φ X

namespace SmoothTensorialAt

variable {I} {Φ : (∀ y : M, TangentSpace I y) → A} {x : M}

/-- Locality follows from multiplication by a function which equals one
on a neighborhood and forces the two fields to agree everywhere. -/
theorem congr (h : SmoothTensorialAt I Φ x) {X Y : ∀ y : M, TangentSpace I y}
    (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x)
    (he : ∀ᶠ y in 𝓝 x, X y = Y y) : Φ X = Φ Y := by
  classical
  let f (y : M) : ℝ := if X y = Y y then 1 else 0
  have hf : CMDiffAt ∞ f x := (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    (he.mono fun y hy => by simp [f, hy])
  have hfx : f x = 1 := by simp [f, he.self_of_nhds]
  have eqn : f • X = f • Y := by
    funext y
    simp only [Pi.smul_apply', f]
    split_ifs with h' <;> simp [*]
  calc
    Φ X = Φ (f • X) := by rw [h.smul hf hX, hfx, one_smul]
    _ = Φ (f • Y) := congrArg Φ eqn
    _ = Φ Y := by rw [h.smul hf hY, hfx, one_smul]

theorem zero (h : SmoothTensorialAt I Φ x) : Φ 0 = 0 := by
  simpa using (h.smul (f := fun _ => 0) (X := 0) contMDiffAt_const (contMDiffAt_zeroSection ..))

theorem sum (h : SmoothTensorialAt I Φ x) {ι : Type*} (s : Finset ι)
    (X : ι → ∀ y : M, TangentSpace I y) (hX : ∀ i ∈ s, CMDiffAt ∞ (T% (X i)) x) :
    Φ (fun y => ∑ i ∈ s, X i y) = ∑ i ∈ s, Φ (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact h.zero
  | insert i s hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hX
    simp only [Finset.sum_insert hi, ← ih hX.2]
    exact h.add hX.1 (.sum_section hX.2)

variable [FiniteDimensional ℝ E]

/-- Smooth local frames expand each argument as a finite linear combination.
The scalar coefficients at the point are fixed by its tangent value. -/
theorem pointwise (h : SmoothTensorialAt I Φ x) {X Y : ∀ y : M, TangentSpace I y}
    (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x) (hxy : X x = Y x) :
    Φ X = Φ Y := by
  let t := trivializationAt E (TangentSpace I : M → Type _) x
  have ht : x ∈ t.baseSet := mem_baseSet_trivializationAt' _
  let b := Basis.ofVectorSpace ℝ E
  let e := t.localFrame b
  let c := t.localFrameCoeff I b
  have he i : CMDiffAt ∞ (T% (e i)) x := contMDiffAt_localFrame_of_mem ∞ _ b i ht
  have hc {Z : ∀ y : M, TangentSpace I y} (hZ : CMDiffAt ∞ (T% Z) x) i :
      CMDiffAt ∞ (LinearMap.piApply (c i) Z) x := contMDiffAt_localFrameCoeff b ht hZ i
  have expand {Z : ∀ y : M, TangentSpace I y} (hZ : CMDiffAt ∞ (T% Z) x) :
      Φ Z = ∑ i, c i x (Z x) • Φ (e i) := by
    have hs i : CMDiffAt ∞ (T% ((LinearMap.piApply (c i) Z) • e i)) x :=
      (hc hZ i).smul_section (he i)
    calc
      Φ Z = Φ (fun y => ∑ i, c i y (Z y) • e i y) :=
        h.congr hZ (.sum_section fun i _ => hs i) (t.eventually_eq_localFrame_sum_coeff_smul b ht)
      _ = ∑ i, Φ ((LinearMap.piApply (c i) Z) • e i) :=
        h.sum Finset.univ _ (fun i _ => hs i)
      _ = _ := Finset.sum_congr rfl fun i _ => h.smul (hc hZ i) (he i)
  rw [expand hX, expand hY, hxy]

/-- The uniquely determined fiberwise linear evaluation of a smooth tensorial germ. -/
def linear (h : SmoothTensorialAt I Φ x) : TangentSpace I x →ₗ[ℝ] A where
  toFun v := Φ (extend E v)
  map_add' v w := by
    have hv := contMDiffAt_extend (k := ∞) I E v
    have hw := contMDiffAt_extend (k := ∞) I E w
    exact (h.pointwise (contMDiffAt_extend I E (v + w)) (hv.add_section hw)
      (by simp)).trans (h.add hv hw)
  map_smul' r v := by
    have hv := contMDiffAt_extend (k := ∞) I E v
    have hr : CMDiffAt ∞ (fun _ : M => r) x := contMDiffAt_const
    exact (h.pointwise (contMDiffAt_extend I E (r • v)) (hr.smul_section hv)
      (by simp)).trans (h.smul hr hv)

theorem linear_apply (h : SmoothTensorialAt I Φ x) (X : ∀ y : M, TangentSpace I y)
    (hX : CMDiffAt ∞ (T% X) x) : h.linear (X x) = Φ X :=
  h.pointwise (contMDiffAt_extend I E _) hX (extend_apply_self _ _)

end SmoothTensorialAt
end Taghavi
