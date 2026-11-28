module

public import Taghavi.Cotangent
public import Mathlib.Topology.UnitInterval

/-! # Composing Liouville transport on a cotangent bundle

All map identities used for differentiation hold on neighborhoods of the actual
initial data. Individual maps can be extended arbitrarily outside those neighborhoods.
-/

@[expose] public section
noncomputable section
namespace Taghavi.Cotangent
open Bundle Filter Set
open scoped Manifold Bundle Topology

variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
variable {I : ModelWithCorners ℝ E K} [TopologicalSpace M] [ChartedSpace K M] [IsManifold I 1 M]

/-- The time-s map, as a germ at z, preserves the energy and transports the
intrinsic Liouville form by `-s dH`. -/
structure FlowPullbackAt (I : ModelWithCorners ℝ E K) [IsManifold I 1 M]
    (H : BundleSpace I M → ℝ) (f : BundleSpace I M → BundleSpace I M) (s : ℝ) (z : BundleSpace I M) : Prop where
  differentiable : MDifferentiableAt (BundleModel I) (BundleModel I) f z
  energy : H ∘ f =ᶠ[𝓝 z] H
  form : ∀ w, tautological I (f z) (mfderiv (BundleModel I) (BundleModel I) f z w) =
    tautological I z w - s * mvfderiv (BundleModel I) H z w

variable {H : BundleSpace I M → ℝ} {f g : BundleSpace I M → BundleSpace I M} {z : BundleSpace I M}

/-- A germ may be replaced by any representative with the same values nearby. -/
theorem FlowPullbackAt.congr {s : ℝ} (hf : FlowPullbackAt I H f s z) (same : g =ᶠ[𝓝 z] f) :
    FlowPullbackAt I H g s z := by
  refine ⟨hf.differentiable.congr_of_eventuallyEq same, (same.fun_comp H).trans hf.energy, ?_⟩
  intro w
  have eq := same.mfderiv_eq (I := BundleModel I) (I' := BundleModel I)
  change mfderiv (BundleModel I) (BundleModel I) g z = mfderiv (BundleModel I) (BundleModel I) f z at eq
  rw [eq, same.self_of_nhds]
  exact hf.form w

/-- Two successive segments add their times. The second segment starts at `f z`;
the energy differential is transported by differentiating conservation on a neighborhood. -/
theorem FlowPullbackAt.comp {s t : ℝ} (first : FlowPullbackAt I H f s z)
    (second : FlowPullbackAt I H g t (f z))
    (dH : MDifferentiableAt (BundleModel I) 𝓘(ℝ, ℝ) H (f z)) :
    FlowPullbackAt I H (g ∘ f) (s + t) z := by
  refine ⟨second.differentiable.comp z first.differentiable,
    (second.energy.comp_tendsto first.differentiable.continuousAt).trans first.energy, ?_⟩
  intro w
  have energy := first.energy.mfderiv_eq (I := BundleModel I) (I' := 𝓘(ℝ, ℝ))
  change mfderiv (BundleModel I) 𝓘(ℝ, ℝ) (H ∘ f) z = mfderiv (BundleModel I) 𝓘(ℝ, ℝ) H z at energy
  have de : mvfderiv (BundleModel I) H (f z)
      (mfderiv (BundleModel I) (BundleModel I) f z w) = mvfderiv (BundleModel I) H z w := by
    change mfderiv (BundleModel I) 𝓘(ℝ, ℝ) H (f z) _ = mfderiv (BundleModel I) 𝓘(ℝ, ℝ) H z _
    rw [← mfderiv_comp_apply z dH first.differentiable, energy]
    rfl
  rw [mfderiv_comp_apply z second.differentiable first.differentiable]
  change tautological I (g (f z)) _ = _
  rw [second.form, de, first.form]
  ring

/-- A finite chain of local segments gives the identity for the actual flow map
at the final time, provided the flow law holds near the chosen initial point at
each join. The local segments need not use the same coordinate chart. -/
theorem flowPullback_at_end_of_steps (flow : ℝ → BundleSpace I M → BundleSpace I M)
    (time : Nat → ℝ) (n : Nat) (startTime : time 0 = 0) (start : flow 0 =ᶠ[𝓝 z] id)
    (law : ∀ i < n, flow (time (i+1)) =ᶠ[𝓝 z] flow (time (i+1) - time i) ∘ flow (time i))
    (regularity : ∀ i < n, MDifferentiableAt (BundleModel I) 𝓘(ℝ, ℝ) H (flow (time i) z))
    (segments : ∀ i < n, FlowPullbackAt I H (flow (time (i+1) - time i))
      (time (i+1) - time i) (flow (time i) z)) :
    FlowPullbackAt I H (flow (time n)) (time n) z := by
  have prefixes (j : Nat) (hj : j ≤ n) : FlowPullbackAt I H (flow (time j)) (time j) z := by
    induction j with
    | zero =>
      rw [startTime]
      have identity : FlowPullbackAt I H id 0 z := by
        refine ⟨mdifferentiableAt_id, EventuallyEq.rfl, ?_⟩
        intro w
        simp [mfderiv_id]
      exact identity.congr start
    | succ i ih =>
      have hi : i < n := hj
      have joined := (ih (Nat.le_of_lt hi)).comp (segments i hi) (regularity i hi)
      rw [add_sub_cancel] at joined
      exact joined.congr (law i hi)
  exact prefixes n (Nat.le_refl _)

/-- An open cover of the actual time interval suffices. Compactness supplies the common
subdivision, even when the chart and proof of local transport depend on the subinterval. -/
theorem flowPullback_of_open_time_cover {ι : Type*} {T : ℝ} (hT : 0 ≤ T)
    (flow : ℝ → BundleSpace I M → BundleSpace I M)
    (cover : ι → Set (Icc 0 T)) (openCover : ∀ j, IsOpen (cover j))
    (covers : univ ⊆ ⋃ j, cover j) (start : flow 0 =ᶠ[𝓝 z] id)
    (law : ∀ a b : Icc 0 T, a ≤ b → flow b =ᶠ[𝓝 z] flow (b - a) ∘ flow a)
    (regularity : ∀ a : Icc 0 T, MDifferentiableAt (BundleModel I) 𝓘(ℝ, ℝ) H (flow a z))
    (localTransport : ∀ j (a b : Icc 0 T), a ≤ b → Icc a b ⊆ cover j →
      FlowPullbackAt I H (flow (b - a)) (b - a) (flow a z)) :
    FlowPullbackAt I H (flow T) T z := by
  obtain ⟨time, t0, mono, ⟨n, tend⟩, inside⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hT openCover covers
  have result := flowPullback_at_end_of_steps flow (fun i => (time i : ℝ)) n t0 start
    (fun i _ => law _ _ (mono (Nat.le_succ i))) (fun i _ => regularity (time i))
    (fun i _ => (inside i).elim fun j hj => localTransport j _ _ (mono (Nat.le_succ i)) hj)
  simpa only [tend n le_rfl] using result

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Position and momentum in a cotangent chart. -/
abbrev coordinates (q : M → F) (p : BundleSpace I M → F →L[ℝ] ℝ) (y : BundleSpace I M) :
    Phase F := (q y.1, p y)

/-- The defining covector transformation and differentiability in cotangent coordinates.
Only chart properties at the indicated point are used. -/
structure CotangentCoordinatesAt (q : M → F) (p : BundleSpace I M → F →L[ℝ] ℝ)
    (y : BundleSpace I M) : Prop where
  base : MDifferentiableAt I 𝓘(ℝ, F) q y.1
  covector : (p y).comp (mfderiv I 𝓘(ℝ, F) q y.1) = y.2
  differentiable : MDifferentiableAt (BundleModel I) 𝓘(ℝ, Phase F) (coordinates q p) y

/-- Convert the coordinate Hamilton equations on one segment into the intrinsic pullback.
The time map and the Hamiltonian agree with their coordinate representatives as germs;
no identity for the manifold one-form or conservation of the manifold energy is assumed. -/
theorem flowPullback_of_cotangent_segment {q : M → F} {p : BundleSpace I M → F →L[ℝ] ℝ}
    (source : CotangentCoordinatesAt q p z) (target : CotangentCoordinatesAt q p (f z))
    (df : MDifferentiableAt (BundleModel I) (BundleModel I) f z)
    {h : Phase F → ℝ} {X : Phase F → Phase F} {U : Set (Phase F)}
    (hU : IsOpen U) (ham : ∀ y ∈ U, HasFDerivAt h (omega (X y)) y)
    (hom : ∀ y ∈ U, ∀ r : ℝ, 0 < r → h (y.1, r • y.2) = h y)
    (localFlow : ℝ × Phase F → Phase F) {T : ℝ} (hT : 0 ≤ T)
    (seg : VariationalSegment U X localFlow (coordinates q p z) T)
    (conjugacy : coordinates q p ∘ f =ᶠ[𝓝 z] (fun y => localFlow (T, y)) ∘ coordinates q p)
    (sourceH : H =ᶠ[𝓝 z] h ∘ coordinates q p)
    (targetH : H =ᶠ[𝓝 (f z)] h ∘ coordinates q p) : FlowPullbackAt I H f T z := by
  let C := coordinates q p
  let φ (y : Phase F) := localFlow (T, y)
  have endMem : T ∈ Icc 0 T := right_mem_Icc.mpr hT
  have initial : localFlow (0, C z) = C z := seg.initial.self_of_nhds
  have zU : C z ∈ U := by
    rw [← initial]
    exact (seg.nearby.self_of_nhds 0 (left_mem_Icc.mpr hT)).1
  have dφ : HasFDerivAt φ (seg.J T) (C z) := seg.spatial T endMem
  have conserved : h ∘ φ =ᶠ[𝓝 (C z)] h := by
    filter_upwards [seg.nearby, seg.initial] with y hy h0
    exact (energy_on_segment (fun s hs => ham _ (hy s hs).1)
      (fun s hs => (hy s hs).2) T endMem).trans (congrArg h h0)
  have orbit : C (f z) = φ (C z) := conjugacy.self_of_nhds
  have dc := conjugacy.mfderiv_eq (I := BundleModel I) (I' := 𝓘(ℝ, Phase F))
  change mfderiv (BundleModel I) 𝓘(ℝ, Phase F) (C ∘ f) z =
    mfderiv (BundleModel I) 𝓘(ℝ, Phase F) (φ ∘ C) z at dc
  rw [mfderiv_comp z target.differentiable df,
    mfderiv_comp z dφ.differentiableAt.mdifferentiableAt source.differentiable] at dc
  have dφ' : mfderiv 𝓘(ℝ, Phase F) 𝓘(ℝ, Phase F) φ (C z) = seg.J T := by
    rw [mfderiv_eq_fderiv, dφ.fderiv]
    rfl
  rw [dφ'] at dc
  have energy := sourceH.mfderiv_eq (I := BundleModel I) (I' := 𝓘(ℝ, ℝ))
  change mfderiv (BundleModel I) 𝓘(ℝ, ℝ) H z =
    mfderiv (BundleModel I) 𝓘(ℝ, ℝ) (h ∘ C) z at energy
  rw [mfderiv_comp z (ham _ zU).differentiableAt.mdifferentiableAt source.differentiable] at energy
  have dh : mfderiv 𝓘(ℝ, Phase F) 𝓘(ℝ, ℝ) h (C z) = omega (X (C z)) := by
    rw [mfderiv_eq_fderiv, (ham _ zU).fderiv]
    rfl
  rw [dh] at energy
  refine ⟨df, ?_, ?_⟩
  · exact (targetH.comp_tendsto df.continuousAt).trans ((conjugacy.fun_comp h).trans
      ((conserved.comp_tendsto source.differentiable.continuousAt).trans sourceH.symm))
  · intro w
    have sourceForm := tautological_in_coordinates I q p z source.base source.covector source.differentiable
    have targetForm := tautological_in_coordinates I q p (f z) target.base target.covector target.differentiable
    let v := mfderiv (BundleModel I) 𝓘(ℝ, Phase F) C z w
    have jac : mfderiv (BundleModel I) 𝓘(ℝ, Phase F) C (f z)
        (mfderiv (BundleModel I) (BundleModel I) f z w) = seg.J T v :=
      congrArg (fun L => DFunLike.coe L w) dc
    have dHw : mvfderiv (BundleModel I) H z w = omega (X (C z)) v :=
      congrArg (fun L => DFunLike.coe L w) energy
    rw [← sourceForm, ← targetForm, dHw]
    exact (congrArg (fun u : Phase F => theta (C (f z)) u) jac).trans
      ((congrArg (fun u : Phase F => theta u (seg.J T v)) orbit).trans
        (pullback_on_segment hU ham hom hT seg.initial seg.nearby seg.spatial seg.field (seg.variational v)))

end Taghavi.Cotangent
