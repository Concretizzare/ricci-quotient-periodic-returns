module

public import Taghavi.Variational
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Positive returns of a homogeneous Hamiltonian on the cotangent bundle -/

@[expose] public section
noncomputable section
namespace Taghavi.Cotangent
open Bundle Set Filter
open scoped Manifold Bundle Topology

variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
variable (I : ModelWithCorners ℝ E K) [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold I 1 M] [IsManifold I (1 + 1) M] [I.Boundaryless]

local instance : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
  TangentBundle.contMDiffVectorBundle

/-- The spatial part of the intrinsic Liouville identity in a chart containing a
return point. The trajectory between its two endpoints may go outside this chart. -/
theorem spatial_pullback_at_return (H : BundleSpace I M → ℝ)
    (flow : ℝ → BundleSpace I M → BundleSpace I M) (a : BundleSpace I M)
    {x : Phase E} {T : ℝ} (hx : x ∈ (extChartAt (BundleModel I) a).target)
    (returns : flow T ((extChartAt (BundleModel I) a).symm x) = (extChartAt (BundleModel I) a).symm x)
    (dH : MDifferentiableAt (BundleModel I) 𝓘(ℝ, ℝ) H ((extChartAt (BundleModel I) a).symm x))
    (transport : FlowPullbackAt I H (flow T) T ((extChartAt (BundleModel I) a).symm x))
    (w : Phase E) :
    theta x (fderiv ℝ (fun y => chartFlow I a flow (T, y)) x w) =
      theta x w - T * fderiv ℝ (H ∘ (extChartAt (BundleModel I) a).symm) x w := by
  let c := extChartAt (BundleModel I) a
  let y := c.symm x
  have hy : y ∈ c.source := c.map_target hx
  have right : c y = x := c.right_inv hx
  have base : y.1 ∈ (chartAt K a.1).source := by
    change y ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) a).source at hy
    rw [FiberBundle.extChartAt] at hy
    exact hy.1.1
  have dF : MDifferentiableAt (BundleModel I) 𝓘(ℝ, Phase E) c y :=
    mdifferentiableAt_extChartAt (by simpa only [c, extChartAt_source] using hy)
  have dR : MDifferentiableAt 𝓘(ℝ, Phase E) (BundleModel I) c.symm x := by
    simpa only [(BundleModel I).range_eq_univ, mdifferentiableWithinAt_univ] using
      (mdifferentiableWithinAt_extChartAt_symm hx)
  have cancel : (mfderiv (BundleModel I) 𝓘(ℝ, Phase E) c y).comp
      (mfderiv 𝓘(ℝ, Phase E) (BundleModel I) c.symm x) = ContinuousLinearMap.id ℝ _ := by
    simpa only [(BundleModel I).range_eq_univ, mfderivWithin_univ] using
      (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hx)
  have coords := cotangentCoordinatesAt_chart I a.1 y base
  have taut := tautological_in_coordinates I _ _ y coords.base coords.covector coords.differentiable
  have F : (theta (c y)).comp (mfderiv (BundleModel I) 𝓘(ℝ, Phase E) c y) =
      tautological I y := by
    change (theta ((extChartAt (BundleModel I) a) y)).comp
      (mfderiv (BundleModel I) 𝓘(ℝ, Phase E) (extChartAt (BundleModel I) a) y) = _
    rw [extChartAt_eq_coordinates]
    exact taut
  rw [right] at F
  let v := mfderiv 𝓘(ℝ, Phase E) (BundleModel I) c.symm x w
  have scalar : theta x w = tautological I y v := by
    have undo : mfderiv (BundleModel I) 𝓘(ℝ, Phase E) c y v = w :=
      congrArg (fun L => DFunLike.coe L w) cancel
    exact (congrArg (theta x) undo).symm.trans (congrArg (fun L => DFunLike.coe L v) F)
  have h := mfderiv_comp x dH dR
  rw [mfderiv_eq_fderiv] at h
  have energy : fderiv ℝ (H ∘ c.symm) x w = mvfderiv (BundleModel I) H y v :=
    congrArg (fun L => DFunLike.coe L w) h
  have dF' : MDifferentiableAt (BundleModel I) 𝓘(ℝ, Phase E) c (flow T y) := returns ▸ dF
  have chain := mfderiv_comp x dF' (transport.differentiable.comp x dR)
  rw [mfderiv_comp x transport.differentiable dR, mfderiv_eq_fderiv] at chain
  have derivative : fderiv ℝ (fun u => chartFlow I a flow (T, u)) x w =
      mfderiv (BundleModel I) 𝓘(ℝ, Phase E) c (flow T y)
        (mfderiv (BundleModel I) (BundleModel I) (flow T) y v) :=
    congrArg (fun L => DFunLike.coe L w) chain
  have tr := transport.form v
  change tautological I (flow T y) _ = tautological I y v - T * mvfderiv (BundleModel I) H y v at tr
  have ret : flow T y = y := returns
  rw [ret] at tr derivative
  rw [derivative, scalar, energy]
  exact (congrArg (fun L => DFunLike.coe L (mfderiv (BundleModel I) (BundleModel I) (flow T) y v)) F).trans tr

/-- Local regularity of the Hamiltonian and its flow at the two endpoints of a return.
The domain records the actual existence times of the flow. The coordinate neighborhood
only restricts the initial point, with no restriction on the intermediate trajectory. -/
structure ReturnNeighborhood (H : BundleSpace I M → ℝ)
    (flow : ℝ → BundleSpace I M → BundleSpace I M)
    (domain : Set (ℝ × BundleSpace I M)) (P : Set (BundleSpace I M)) (a : BundleSpace I M) where
  region : Set (Phase E)
  open_region : IsOpen region
  center : extChartAt (BundleModel I) a a ∈ region
  target : region ⊆ (extChartAt (BundleModel I) a).target
  inDomain : ∀ x ∈ region, (extChartAt (BundleModel I) a).symm x ∈ P
  X : Phase E → Phase E
  energy : ContDiffOn ℝ 1 (H ∘ (extChartAt (BundleModel I) a).symm) region
  hamilton : ∀ x ∈ region, HasFDerivAt (H ∘ (extChartAt (BundleModel I) a).symm) (omega (X x)) x
  homogeneous : ∀ x ∈ region, ∀ r : ℝ, 0 < r →
    (H ∘ (extChartAt (BundleModel I) a).symm) (x.1, r • x.2) =
    (H ∘ (extChartAt (BundleModel I) a).symm) x
  atReturn : ∀ x ∈ region, ∀ t : ℝ, 0 < t →
    (t, (extChartAt (BundleModel I) a).symm x) ∈ domain →
    flow t ((extChartAt (BundleModel I) a).symm x) = (extChartAt (BundleModel I) a).symm x →
    DifferentiableAt ℝ (chartFlow I a flow) (t, x) ∧
      HasDerivAt (fun u => chartFlow I a flow (u, x)) (X x) t

variable {H : BundleSpace I M → ℝ} {flow : ℝ → BundleSpace I M → BundleSpace I M}
  {domain : Set (ℝ × BundleSpace I M)} {P : Set (BundleSpace I M)}

/-- Given intrinsic transport at each positive return, actual periodicity makes the
Hamiltonian constant on every connected open subset of an endpoint chart. -/
theorem constant_on_return_chart {a : BundleSpace I M}
    (N : ReturnNeighborhood I H flow domain P a) {U : Set (Phase E)}
    (included : U ⊆ N.region) (hU : IsOpen U) (connected : IsPreconnected U)
    (dH : ∀ y ∈ P, MDifferentiableAt (BundleModel I) 𝓘(ℝ, ℝ) H y)
    (transport : ∀ y ∈ P, ∀ t : ℝ, 0 < t → (t, y) ∈ domain → flow t y = y →
      FlowPullbackAt I H (flow t) t y)
    (periodic : ∀ y ∈ P, ∃ t : ℝ, 0 < t ∧ (t, y) ∈ domain ∧ flow t y = y) :
    ∃ k : ℝ, ∀ x ∈ U, H ((extChartAt (BundleModel I) a).symm x) = k := by
  let c := extChartAt (BundleModel I) a
  let h := H ∘ c.symm
  let φ := chartFlow I a flow
  let available : Set (ℝ × Phase E) := {p | (p.1, c.symm p.2) ∈ domain ∧ flow p.1 (c.symm p.2) = c.symm p.2}
  apply Taghavi.constant_of_periodic_coordinate_flow h φ available U hU connected (N.energy.mono included)
  · intro x hx _
    have hr := included hx
    obtain ⟨t, ht, valid, ret⟩ := periodic _ (N.inDomain x hr)
    exact ⟨t, ht, ⟨valid, ret⟩, (congrArg c ret).trans (c.right_inv (N.target hr))⟩
  · intro x hx regular t ht hav _
    have hr := included hx
    obtain ⟨valid, ret⟩ := hav
    obtain ⟨joint, velocity⟩ := N.atReturn x hr t ht valid ret
    let B := fderiv ℝ φ (t, x)
    have jet : HasFDerivAt φ B (t, x) := joint.hasFDerivAt
    have dt : HasDerivAt (fun u => φ (u, x)) (B (1, 0)) t :=
      jet.comp_hasDerivAt_of_eq t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)) rfl
    have time : B (1, 0) = N.X x := dt.unique velocity
    have space := jet.comp x ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
    refine ⟨B, theta x, joint.hasFDerivAt, ?_, ?_, ?_⟩
    · intro w
      have col : B (0, w) = fderiv ℝ (fun y => φ (t, y)) x w :=
        congrArg (fun L => DFunLike.coe L w) space.fderiv.symm
      rw [col]
      exact spatial_pullback_at_return I H flow a (N.target hr) ret (dH _ (N.inDomain x hr))
        (transport _ (N.inDomain x hr) t ht valid ret) w
    · rw [time]
      exact theta_hamiltonian_zero (N.hamilton x hr) (N.homogeneous x hr)
    · rw [time]
      intro zero
      exact regular ((N.hamilton x hr).fderiv.trans (by rw [zero, omega_zero]))

/-- Periodic orbits of a given intrinsic flow force its Hamiltonian to be locally
constant on its phase domain. The domain may be disconnected. The analytic hypotheses
are endpoint regularity and the Liouville identity at actual positive returns. -/
theorem locallyConstant_of_periodic_returns
    (charts : ∀ a ∈ P, Nonempty (ReturnNeighborhood I H flow domain P a))
    (dH : ∀ y ∈ P, MDifferentiableAt (BundleModel I) 𝓘(ℝ, ℝ) H y)
    (transport : ∀ y ∈ P, ∀ t : ℝ, 0 < t → (t, y) ∈ domain → flow t y = y →
      FlowPullbackAt I H (flow t) t y)
    (periodic : ∀ y ∈ P, ∃ t : ℝ, 0 < t ∧ (t, y) ∈ domain ∧ flow t y = y) :
    IsLocallyConstant (fun y : P => H y) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro y
  obtain ⟨N⟩ := charts y.val y.property
  let c := extChartAt (BundleModel I) y.val
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp N.open_region _ N.center
  obtain ⟨k, fixed⟩ := constant_on_return_chart I N sub Metric.isOpen_ball
    (convex_ball _ _).isPreconnected dH transport periodic
  have center := fixed (c y.val) (Metric.mem_ball_self hr)
  have ymem : y.val ∈ c.source := mem_extChartAt_source y.val
  change H (c.symm (c y.val)) = k at center
  rw [c.left_inv ymem] at center
  have inBall : ∀ᶠ z : P in 𝓝 y, c z.val ∈ Metric.ball (c y.val) r :=
    ((continuousAt_extChartAt (I := BundleModel I) y.val).comp continuousAt_subtype_val)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have inChart : ∀ᶠ z : P in 𝓝 y, z.val ∈ c.source :=
    continuousAt_subtype_val ((isOpen_extChartAt_source (I := BundleModel I) y.val).mem_nhds ymem)
  filter_upwards [inBall, inChart] with z hz hs
  exact ((congrArg H (c.left_inv hs)).symm.trans (fixed (c z.val) hz)).trans center.symm

end Taghavi.Cotangent
