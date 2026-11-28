module

public import Taghavi.RicciChartConnection
public import Taghavi.SmoothTensoriality
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Tensoriality of Levi-Civita curvature on arbitrary smooth fields -/

@[expose] public section
noncomputable section

namespace Taghavi.RicciIntrinsic
open Bundle FiberBundle Set Filter VectorField
open scoped Manifold ContDiff Topology

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "cov" => CovariantDerivative.leviCivitaConnection I M

/-- Directional covariant derivative of a vector field. -/
def nabla (X Z : (∀ y : M, TangentSpace I y)) : (∀ y : M, TangentSpace I y) := fun y => cov Z y (X y)

/-- A vector field acting on a real-valued function. -/
def act (X : (∀ y : M, TangentSpace I y)) (f : M → ℝ) (y : M) : ℝ := mvfderiv I f y (X y)

private theorem nabla_add_left (X Y Z : (∀ y : M, TangentSpace I y)) :
    nabla I (X + Y) Z = nabla I X Z + nabla I Y Z := by
  funext y
  exact (cov Z y).map_add _ _

private theorem nabla_smul_left (f : M → ℝ) (X Z : (∀ y : M, TangentSpace I y)) :
    nabla I (f • X) Z = f • nabla I X Z := by
  funext y
  exact (cov Z y).map_smul _ _

private theorem nabla_add_right (X : (∀ y : M, TangentSpace I y)) {Y Z : (∀ y : M, TangentSpace I y)} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    nabla I X (Y + Z) x = nabla I X Y x + nabla I X Z x := by
  unfold nabla
  rw [(cov).isCovariantDerivativeOn.add (s := Set.univ) hY hZ]
  rfl

private theorem nabla_smul_right (X : (∀ y : M, TangentSpace I y)) {f : M → ℝ} {Z : (∀ y : M, TangentSpace I y)} {x : M}
    (hf : MDiffAt f x) (hZ : MDiffAt (T% Z) x) :
    nabla I X (f • Z) x = f x • nabla I X Z x + act I X f x • Z x := by
  unfold nabla act
  rw [(cov).isCovariantDerivativeOn.leibniz (s := Set.univ) hZ hf]
  rfl

private theorem nabla_congr (X : (∀ y : M, TangentSpace I y)) {Y Z : (∀ y : M, TangentSpace I y)} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (he : ∀ᶠ y in 𝓝 x, Y y = Z y) : nabla I X Y x = nabla I X Z x := by
  exact DFunLike.congr_fun ((cov).isCovariantDerivativeOn.congr_of_eventuallyEq hY hZ univ_mem he) _

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem nearDiff {X : (∀ y : M, TangentSpace I y)} {x : M} (hX : CMDiffAt ∞ (T% X) x) :
    ∀ᶠ y in 𝓝 x, MDiffAt (T% X) y :=
  ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hX.of_le (by simp))).mono
    fun _ h => h.mdifferentiableAt one_ne_zero

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem nearScalarDiff {f : M → ℝ} {x : M} (hf : CMDiffAt ∞ f x) :
    ∀ᶠ y in 𝓝 x, MDiffAt f y :=
  ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hf.of_le (by simp))).mono
    fun _ h => h.mdifferentiableAt one_ne_zero

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem smooth_act {X : (∀ y : M, TangentSpace I y)} {f : M → ℝ} {x : M}
    (hX : CMDiffAt ∞ (T% X) x) (hf : CMDiffAt ∞ f x) :
    CMDiffAt ∞ (act I X f) x := by
  have hBundle : CMDiffAt ∞
      (fun y ↦ (mfderiv I 𝓘(ℝ, ℝ) f y (X y) : TangentBundle 𝓘(ℝ, ℝ) ℝ)) x :=
    ContMDiffAt.clm_apply_of_inCoordinates (hf.mfderiv_const (by simp)) hX hf
  convert (contMDiffAt_totalSpace.mp hBundle).2
  simp
  rfl

/-- Analytic regularity of the iterated derivatives used below. -/
def SmoothConnection : Prop := ∀ {X Z : (∀ y : M, TangentSpace I y)} {x : M},
  CMDiffAt ∞ (T% X) x → CMDiffAt ∞ (T% Z) x → CMDiffAt ∞ (T% (nabla I X Z)) x

/-- A Lie bracket acts on scalars as the commutator of two directional derivatives. -/
def BracketActsOnScalars : Prop := ∀ {X Y : (∀ y : M, TangentSpace I y)} {f : M → ℝ} {x : M},
  CMDiffAt ∞ (T% X) x → CMDiffAt ∞ (T% Y) x → CMDiffAt ∞ f x →
    act I (mlieBracket I X Y) f x = act I X (act I Y f) x - act I Y (act I X f) x

theorem slot_one (reg : SmoothConnection I (M := M)) {Y Z : (∀ y : M, TangentSpace I y)} {x : M}
    (_hY : CMDiffAt ∞ (T% Y) x) (hZ : CMDiffAt ∞ (T% Z) x) :
    SmoothTensorialAt I (fun X => RicciTensor.commutator I X Y Z x) x where
  add {X W} hX hW := by
    change nabla I (X + W) (nabla I Y Z) x - nabla I Y (nabla I (X + W) Z) x -
      cov Z x (mlieBracket I (X + W) Y x) = _ + _
    rw [nabla_add_left, nabla_add_left,
      nabla_add_right I Y ((reg hX hZ).mdifferentiableAt (by simp))
        ((reg hW hZ).mdifferentiableAt (by simp)),
      mlieBracket_add_left (hX.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp)), map_add]
    simp only [Pi.add_apply, RicciTensor.commutator, nabla]
    unfold nabla
    abel
  smul {f X} hf hX := by
    change nabla I (f • X) (nabla I Y Z) x - nabla I Y (nabla I (f • X) Z) x -
      cov Z x (mlieBracket I (f • X) Y x) = _
    rw [nabla_smul_left, nabla_smul_left,
      nabla_smul_right I Y (hf.mdifferentiableAt (by simp)) ((reg hX hZ).mdifferentiableAt (by simp)),
      mlieBracket_smul_left (hf.mdifferentiableAt (by simp)) (hX.mdifferentiableAt (by simp))]
    simp only [map_add, map_neg, map_smul, Pi.smul_apply', RicciTensor.commutator, nabla, act, neg_smul, smul_sub]
    unfold nabla
    abel

theorem slot_two (reg : SmoothConnection I (M := M)) {X Z : (∀ y : M, TangentSpace I y)} {x : M}
    (hX : CMDiffAt ∞ (T% X) x) (hZ : CMDiffAt ∞ (T% Z) x) :
    SmoothTensorialAt I (fun Y => RicciTensor.commutator I X Y Z x) x where
  add {Y W} hY hW := by
    rw [RicciTensor.commutator_swap I X, (slot_one I reg hX hZ).add hY hW,
      RicciTensor.commutator_swap I X Y, RicciTensor.commutator_swap I X W]
    abel
  smul {f Y} hf hY := by
    rw [RicciTensor.commutator_swap I X, (slot_one I reg hX hZ).smul hf hY,
      RicciTensor.commutator_swap I X Y, smul_neg]

private theorem nested_add (reg : SmoothConnection I (M := M)) {X Y Z W : (∀ y : M, TangentSpace I y)} {x : M}
    (hY : CMDiffAt ∞ (T% Y) x) (hZ : CMDiffAt ∞ (T% Z) x) (hW : CMDiffAt ∞ (T% W) x) :
    nabla I X (nabla I Y (Z + W)) x = nabla I X (nabla I Y Z) x + nabla I X (nabla I Y W) x := by
  have h₁ := (reg hY hZ).mdifferentiableAt (by simp)
  have h₂ := (reg hY hW).mdifferentiableAt (by simp)
  rw [← nabla_add_right I X h₁ h₂]
  apply nabla_congr I X ((reg hY (hZ.add_section hW)).mdifferentiableAt (by simp))
    ((reg hY hZ).add_section (reg hY hW) |>.mdifferentiableAt (by simp))
  filter_upwards [nearDiff I hZ, nearDiff I hW] with y hy hw
  exact nabla_add_right I Y hy hw

private theorem nested_smul (reg : SmoothConnection I (M := M)) {X Y Z : (∀ y : M, TangentSpace I y)} {f : M → ℝ} {x : M}
    (hY : CMDiffAt ∞ (T% Y) x) (hZ : CMDiffAt ∞ (T% Z) x) (hf : CMDiffAt ∞ f x) :
    nabla I X (nabla I Y (f • Z)) x =
      (f x • nabla I X (nabla I Y Z) x + act I X f x • nabla I Y Z x) +
      (act I Y f x • nabla I X Z x + act I X (act I Y f) x • Z x) := by
  have hf' := hf.mdifferentiableAt (by simp)
  have hYZ := reg hY hZ
  have hder := smooth_act I hY hf
  rw [← nabla_smul_right I X hf' (hYZ.mdifferentiableAt (by simp)),
    ← nabla_smul_right I X (hder.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp)),
    ← nabla_add_right I X ((hf.smul_section hYZ).mdifferentiableAt (by simp))
      ((hder.smul_section hZ).mdifferentiableAt (by simp))]
  apply nabla_congr I X ((reg hY (hf.smul_section hZ)).mdifferentiableAt (by simp))
    (((hf.smul_section hYZ).add_section (hder.smul_section hZ)).mdifferentiableAt (by simp))
  filter_upwards [nearScalarDiff I hf, nearDiff I hZ] with y hy hz
  exact nabla_smul_right I Y hy hz

theorem slot_three (reg : SmoothConnection I (M := M)) (acts : BracketActsOnScalars I (M := M))
    {X Y : (∀ y : M, TangentSpace I y)} {x : M} (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x) :
    SmoothTensorialAt I (fun Z => RicciTensor.commutator I X Y Z x) x where
  add {Z W} hZ hW := by
    change nabla I X (nabla I Y (Z + W)) x - nabla I Y (nabla I X (Z + W)) x -
      nabla I (mlieBracket I X Y) (Z + W) x = _ + _
    rw [nested_add I reg hY hZ hW, nested_add I reg hX hZ hW,
      nabla_add_right I _ (hZ.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp))]
    simp only [RicciTensor.commutator, nabla]
    unfold nabla
    abel
  smul {f Z} hf hZ := by
    change nabla I X (nabla I Y (f • Z)) x - nabla I Y (nabla I X (f • Z)) x -
      nabla I (mlieBracket I X Y) (f • Z) x = _
    rw [nested_smul I reg hY hZ hf, nested_smul I reg hX hZ hf,
      nabla_smul_right I _ (hf.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp)),
      acts hX hY hf]
    simp only [RicciTensor.commutator, nabla, smul_sub, sub_smul]
    unfold nabla
    abel

/-- The trilinear curvature operator on an individual tangent space. -/
def curvatureOfLaws (reg : SmoothConnection I (M := M)) (acts : BracketActsOnScalars I (M := M))
    (x : M) : RicciTensor.Operator (TangentSpace I x) := by
  let e (v : TangentSpace I x) := extend E v
  have he (v : TangentSpace I x) : CMDiffAt ∞ (T% (e v)) x := contMDiffAt_extend I E v
  refine LinearMap.mk₂ ℝ (fun b c => (slot_one I reg (he b) (he c)).linear) ?_ ?_ ?_ ?_
  · intro b b' c
    ext a
    exact (slot_two I reg (he a) (he c)).linear.map_add b b'
  · intro r b c
    ext a
    exact (slot_two I reg (he a) (he c)).linear.map_smul r b
  · intro b c c'
    ext a
    exact (slot_three I reg acts (he a) (he b)).linear.map_add c c'
  · intro r b c
    ext a
    exact (slot_three I reg acts (he a) (he b)).linear.map_smul r c

/-- Tensorial evaluation on three arbitrary local vector fields. -/
theorem represents_of_laws (reg : SmoothConnection I (M := M)) (acts : BracketActsOnScalars I (M := M)) :
    RicciTensor.Represents I (curvatureOfLaws I reg acts) := by
  intro x X Y Z hX hY hZ
  let ex (v : TangentSpace I x) := extend E v
  have he (v : TangentSpace I x) : CMDiffAt ∞ (T% (ex v)) x := contMDiffAt_extend I E v
  change RicciTensor.commutator I (ex (X x)) (ex (Y x)) (ex (Z x)) x = _
  calc
    _ = RicciTensor.commutator I X (ex (Y x)) (ex (Z x)) x :=
      (slot_one I reg (he _) (he _)).linear_apply X hX
    _ = RicciTensor.commutator I X Y (ex (Z x)) x :=
      (slot_two I reg hX (he _)).linear_apply Y hY
    _ = _ := (slot_three I reg acts hX hY).linear_apply Z hZ

end Taghavi.RicciIntrinsic
