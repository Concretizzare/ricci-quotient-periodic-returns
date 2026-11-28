module

public import Taghavi.SymplecticChart
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Cotangent lifts along an embedding with a smooth retraction

Let `ι : M → V` be a smooth map into a normed space and `r : V → M` a map that is
smooth at the points `ι q` with `r ∘ ι = id`. Pulling a covector back along `r`
gives an ambient momentum `z.2 ∘ Dr`.

* `contMDiff_pullCovector`: the momentum is a `C^∞` function on `T*M`.
* `contMDiff_coLift`: the inverse construction `(q, ξ) ↦ ξ ∘ Dι_q` is `C^∞` on `M × V*`.
* `coLift_pullCovector`: the second map is a left inverse of the first.
* `omega_chart_of_theta`: a `C²` map `Φ : T*M → V × V*` that pulls back `θ` to the
  tautological form preserves `ω` in every standard cotangent chart.
-/

@[expose] public section
noncomputable section
namespace Taghavi.PhaseLift
open Bundle Set Filter Function Cotangent
open scoped Manifold Bundle Topology ContDiff

variable {E K M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
  (I : ModelWithCorners ℝ E K) [TopologicalSpace M] [ChartedSpace K M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The ambient momentum obtained by pulling a covector back along `r` at `ι q`. -/
def pullCovector (ι : M → V) (r : V → M) (z : BundleSpace I M) : V →L[ℝ] ℝ :=
  (z.2 : E →L[ℝ] ℝ).comp (mfderiv 𝓘(ℝ, V) I r (ι z.1) : V →L[ℝ] E)

/-- The intrinsic covector `ξ ∘ Dι_q` of an ambient covector `ξ` at a point `q`. -/
def coLift (ι : M → V) (y : M × (V →L[ℝ] ℝ)) : BundleSpace I M :=
  ⟨y.1, (y.2.comp (mfderiv I 𝓘(ℝ, V) ι y.1 : E →L[ℝ] V) : E →L[ℝ] ℝ)⟩

omit [IsManifold I ∞ M] in
@[simp] theorem coLift_fst (ι : M → V) (y : M × (V →L[ℝ] ℝ)) : (coLift I ι y).1 = y.1 := rfl

theorem chartMomentum_eq (x : M) (z : BundleSpace I M) :
    chartMomentum I x z =
      (z.2 : E →L[ℝ] ℝ).comp ((trivializationAt E (TangentSpace I) x).symmL ℝ z.1) := by
  have scalar : (trivializationAt ℝ (Bundle.Trivial M ℝ) x).continuousLinearMapAt ℝ z.1 =
      ContinuousLinearMap.id ℝ ℝ := Bundle.Trivial.continuousLinearMapAt_trivialization ..
  change ((trivializationAt ℝ (Bundle.Trivial M ℝ) x).continuousLinearMapAt ℝ z.1).comp
    (z.2.comp ((trivializationAt E (TangentSpace I) x).symmL ℝ z.1)) = _
  rw [scalar, ContinuousLinearMap.id_comp]

set_option backward.isDefEq.respectTransparency false in
theorem contMDiffAt_chartMomentum (z0 : BundleSpace I M) :
    ContMDiffAt (BundleModel I) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (chartMomentum I z0.1) z0 := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt (E →L[ℝ] ℝ) (Fiber I : M → Type _) z0.1
  have he : z0 ∈ e.source := by
    change z0.1 ∈ (trivializationAt E (TangentSpace I) z0.1).baseSet ∩
      (trivializationAt ℝ (Bundle.Trivial M ℝ) z0.1).baseSet
    exact ⟨FiberBundle.mem_baseSet_trivializationAt' _, mem_univ _⟩
  exact contMDiffAt_snd.comp z0
    ((e.contMDiffOn (IB := I) (n := ∞)).contMDiffAt (e.open_source.mem_nhds he))

variable {I} in
set_option backward.isDefEq.respectTransparency false in
/-- **Smoothness of the pulled-back momentum.** -/
theorem contMDiffAt_pullCovector {ι : M → V} {r : V → M}
    (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι) (hr : ∀ q, ContMDiffAt 𝓘(ℝ, V) I ∞ r (ι q))
    (hri : ∀ q, r (ι q) = q) (z0 : BundleSpace I M) :
    ContMDiffAt (BundleModel I) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ (pullCovector I ι r) z0 := by
  have hg : ContMDiffAt (BundleModel I) 𝓘(ℝ, V) ∞ (fun z : BundleSpace I M => ι z.1) z0 :=
    (hι _).comp z0 (Bundle.contMDiffAt_proj _)
  have hf : ContMDiffAt ((BundleModel I).prod 𝓘(ℝ, V)) I ∞
      (Function.uncurry (fun (_ : BundleSpace I M) => r)) (z0, ι z0.1) :=
    (hr z0.1).comp (z0, ι z0.1) contMDiffAt_snd
  have hD := ContMDiffAt.mfderiv (fun _ => r) (fun z : BundleSpace I M => ι z.1) hf hg
    (m := ∞) (by simp)
  refine ((contMDiffAt_chartMomentum I z0).clm_comp hD).congr_of_eventuallyEq ?_
  have base : ∀ᶠ z : BundleSpace I M in 𝓝 z0,
      z.1 ∈ (trivializationAt E (TangentSpace I) z0.1).baseSet :=
    (FiberBundle.continuous_proj _ _).continuousAt.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) z0.1).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' _))
  filter_upwards [base] with z hz
  rw [chartMomentum_eq]
  simp only [inTangentCoordinates]
  rw [hri z0.1, hri z.1]
  simp only [ContinuousLinearMap.inCoordinates, TangentBundle.symmL_model_space]
  ext v
  change z.2 (mfderiv 𝓘(ℝ, V) I r (ι z.1) v) =
    z.2 ((trivializationAt E (TangentSpace I) z0.1).symmL ℝ z.1
      ((trivializationAt E (TangentSpace I) z0.1).continuousLinearMapAt ℝ z.1
        (mfderiv 𝓘(ℝ, V) I r (ι z.1) v)))
  rw [Trivialization.symmL_continuousLinearMapAt _ hz]

variable {I} in
set_option backward.isDefEq.respectTransparency false in
/-- **Smoothness of the inverse construction** `(q, ξ) ↦ ξ ∘ Dι_q` on the manifold `M × V*`. -/
theorem contMDiff_coLift {ι : M → V} (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι) :
    ContMDiff (I.prod 𝓘(ℝ, V →L[ℝ] ℝ)) (BundleModel I) ∞ (coLift I ι) := by
  intro y0
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_fst, ?_⟩
  have hD : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] V) ∞
      (inTangentCoordinates I 𝓘(ℝ, V) id ι (fun x => mfderiv I 𝓘(ℝ, V) ι x) y0.1) y0.1 :=
    (hι y0.1).mfderiv_const (by simp)
  have hξ : ContMDiffAt (I.prod 𝓘(ℝ, V →L[ℝ] ℝ)) 𝓘(ℝ, V →L[ℝ] ℝ) ∞
      (fun y : M × (V →L[ℝ] ℝ) => y.2) y0 := contMDiffAt_snd
  refine (hξ.clm_comp (hD.comp y0 contMDiffAt_fst)).congr_of_eventuallyEq
    (Eventually.of_forall fun y => ?_)
  have scalar : (trivializationAt ℝ (Bundle.Trivial M ℝ) y0.1).continuousLinearMapAt ℝ y.1 =
      ContinuousLinearMap.id ℝ ℝ := Bundle.Trivial.continuousLinearMapAt_trivialization ..
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    TangentBundle.continuousLinearMapAt_model_space, coLift, Function.comp_apply, id]
  rw [scalar]
  ext v
  rfl

variable {I} in
/-- The retraction inverts the embedding to first order. -/
theorem mfderiv_retract {ι : M → V} {r : V → M} (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι)
    (hr : ∀ q, ContMDiffAt 𝓘(ℝ, V) I ∞ r (ι q)) (hri : ∀ q, r (ι q) = q) (q : M) :
    (mfderiv 𝓘(ℝ, V) I r (ι q) : V →L[ℝ] E).comp (mfderiv I 𝓘(ℝ, V) ι q : E →L[ℝ] V) =
      ContinuousLinearMap.id ℝ E := by
  have h := mfderiv_comp q ((hr q).mdifferentiableAt (by simp)) ((hι q).mdifferentiableAt (by simp))
  have hid : r ∘ ι = id := funext hri
  rw [hid, mfderiv_id] at h
  exact h.symm

variable {I} in
/-- The pulled-back momentum restricts to the original covector on `T_q M`. -/
theorem pullCovector_comp {ι : M → V} {r : V → M} (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι)
    (hr : ∀ q, ContMDiffAt 𝓘(ℝ, V) I ∞ r (ι q)) (hri : ∀ q, r (ι q) = q)
    (z : BundleSpace I M) :
    (pullCovector I ι r z).comp (mfderiv I 𝓘(ℝ, V) ι z.1 : E →L[ℝ] V) = z.2 := by
  ext w
  exact congrArg (fun L : E →L[ℝ] E => z.2 (L w)) (mfderiv_retract hι hr hri z.1)

variable {I} in
/-- **Left inverse.** -/
theorem coLift_pullCovector {ι : M → V} {r : V → M} (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι)
    (hr : ∀ q, ContMDiffAt 𝓘(ℝ, V) I ∞ r (ι q)) (hri : ∀ q, r (ι q) = q)
    (z : BundleSpace I M) : coLift I ι (z.1, pullCovector I ι r z) = z := by
  obtain ⟨q, ξ⟩ := z
  exact congrArg (TotalSpace.mk q) (pullCovector_comp hι hr hri ⟨q, ξ⟩)

/-- Ambient phase point: position `ι q` and an ambient momentum. -/
def liftPhase (ι : M → V) (p : BundleSpace I M → V →L[ℝ] ℝ) (z : BundleSpace I M) : Phase V :=
  (ι z.1, p z)

variable {I} in
/-- Any ambient momentum restricting to the given covector pulls `θ` back to the
intrinsic tautological form. -/
theorem theta_liftPhase {ι : M → V} {p : BundleSpace I M → V →L[ℝ] ℝ} (z : BundleSpace I M)
    (hι : MDifferentiableAt I 𝓘(ℝ, V) ι z.1)
    (hcov : (p z).comp (mfderiv I 𝓘(ℝ, V) ι z.1 : E →L[ℝ] V) = z.2)
    (hp : MDifferentiableAt (BundleModel I) 𝓘(ℝ, Phase V) (liftPhase I ι p) z) :
    (theta (liftPhase I ι p z)).comp
      (mfderiv (BundleModel I) 𝓘(ℝ, Phase V) (liftPhase I ι p) z) = tautological I z :=
  tautological_in_coordinates I ι p z hι hcov hp

section Chart

variable [FiniteDimensional ℝ E] [I.Boundaryless]

variable {I} in
set_option backward.isDefEq.respectTransparency false in
/-- In a standard chart, a map pulling `θ` back to the tautological form pulls `θ` back to `θ`. -/
theorem theta_chart_pullback {Φ : BundleSpace I M → Phase V}
    (hΦ : ∀ z, MDifferentiableAt (BundleModel I) 𝓘(ℝ, Phase V) Φ z)
    (hθ : ∀ z, (theta (Φ z)).comp (mfderiv (BundleModel I) 𝓘(ℝ, Phase V) Φ z) = tautological I z)
    (a : BundleSpace I M) {y : Phase E} (hy : y ∈ (extChartAt (BundleModel I) a).target) :
    (theta ((Φ ∘ (extChartAt (BundleModel I) a).symm) y)).comp
      (fderiv ℝ (Φ ∘ (extChartAt (BundleModel I) a).symm) y) = theta y := by
  set c := extChartAt (BundleModel I) a with hcdef
  set z := c.symm y with hzdef
  have hz : z ∈ c.source := c.map_target hy
  have hsymm : MDifferentiableAt 𝓘(ℝ, Phase E) (BundleModel I) c.symm y :=
    (SymplecticChart.contMDiffAt_chart_symm I a hy).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (BundleModel I) 𝓘(ℝ, Phase E) c z :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hz)
  have e1 : HasFDerivAt (Φ ∘ c.symm)
      ((mfderiv (BundleModel I) 𝓘(ℝ, Phase V) Φ z).comp
        (mfderiv 𝓘(ℝ, Phase E) (BundleModel I) c.symm y)) y :=
    hasMFDerivAt_iff_hasFDerivAt.mp ((hΦ z).hasMFDerivAt.comp y hsymm.hasMFDerivAt)
  have e2a : HasFDerivAt (c ∘ c.symm)
      ((mfderiv (BundleModel I) 𝓘(ℝ, Phase E) c z).comp
        (mfderiv 𝓘(ℝ, Phase E) (BundleModel I) c.symm y)) y :=
    hasMFDerivAt_iff_hasFDerivAt.mp (hc.hasMFDerivAt.comp y hsymm.hasMFDerivAt)
  have ev : (c ∘ c.symm) =ᶠ[𝓝 y] id := by
    filter_upwards [(isOpen_extChartAt_target a).mem_nhds hy] with y' hy'
    exact c.right_inv hy'
  have e2 := e2a.unique ((hasFDerivAt_id y).congr_of_eventuallyEq ev)
  have hy' : c z = y := c.right_inv hy
  apply ContinuousLinearMap.ext
  intro w
  let w' := mfderiv 𝓘(ℝ, Phase E) (BundleModel I) c.symm y w
  have A := congrArg (fun L => L w') (hθ z)
  have B := congrArg (fun L => L w') (SymplecticChart.theta_comp_mfderiv_chart I a z hz)
  have C : mfderiv (BundleModel I) 𝓘(ℝ, Phase E) c z w' = w :=
    congrArg (fun L : Phase E →L[ℝ] Phase E => L w) e2
  rw [e1.fderiv]
  simp only [ContinuousLinearMap.comp_apply] at A B
  exact A.trans (B.symm.trans (congrArg₂ (fun (p v : Phase E) => theta p v) hy' C))

variable [FiniteDimensional ℝ V]

variable {I} in
/-- **Naturality of `ω`.** A `C²` map `T*M → V × V*` pulling `θ` back to the tautological
form preserves the canonical two-form, read in any standard cotangent chart. -/
theorem omega_chart_of_theta {Φ : BundleSpace I M → Phase V}
    (hΦ : ContMDiff (BundleModel I) 𝓘(ℝ, Phase V) 2 Φ)
    (hθ : ∀ z, (theta (Φ z)).comp (mfderiv (BundleModel I) 𝓘(ℝ, Phase V) Φ z) = tautological I z)
    (a : BundleSpace I M) {x : Phase E} (hx : x ∈ (extChartAt (BundleModel I) a).target)
    (u w : Phase E) :
    omega (fderiv ℝ (Φ ∘ (extChartAt (BundleModel I) a).symm) x u)
      (fderiv ℝ (Φ ∘ (extChartAt (BundleModel I) a).symm) x w) = omega u w := by
  apply omega_preserved_of_theta_pullback
  · exact contMDiffAt_iff_contDiffAt.mp
      ((hΦ _).comp x ((SymplecticChart.contMDiffAt_chart_symm I a hx).of_le (by norm_cast)))
  · filter_upwards [(isOpen_extChartAt_target a).mem_nhds hx] with y hy
    exact theta_chart_pullback (fun z => (hΦ z).mdifferentiableAt (by simp)) hθ a hy

end Chart

end Taghavi.PhaseLift
