module

public import Taghavi.Periodic

/-! # Periodic Hamiltonian dynamics on a cotangent phase domain

The flow is given on an open time–state domain. The coordinate hypotheses concern
ordinary Hamilton equations and joint C² regularity exactly when the two endpoints
are in the chosen chart. No completeness or return-time regularity is required.
-/

@[expose] public section
noncomputable section
namespace Taghavi.Cotangent
open Bundle Set Filter
open scoped Manifold Bundle Topology

variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
variable (I : ModelWithCorners ℝ E K) [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold I 1 M]

/-- Domain and positive-time composition laws for a local flow. All values outside
the domain are immaterial. -/
structure LocalFlowOn (P : Set (BundleSpace I M)) (D : Set (ℝ × BundleSpace I M))
    (φ : ℝ → BundleSpace I M → BundleSpace I M) : Prop where
  open_phase : IsOpen P
  open_domain : IsOpen D
  continuous : ContinuousOn (fun p : ℝ × BundleSpace I M => φ p.1 p.2) D
  initial_time : ∀ y ∈ P, (0, y) ∈ D
  initial : ∀ y ∈ P, φ 0 y = y
  spatial : ∀ t y, (t, y) ∈ D → MDifferentiableAt (BundleModel I) (BundleModel I) (φ t) y
  split : ∀ y ∈ P, ∀ b : ℝ, (b, y) ∈ D → ∀ a ∈ Icc 0 b,
    (a, y) ∈ D ∧ φ a y ∈ P ∧ (b-a, φ a y) ∈ D ∧ φ (b-a) (φ a y) = φ b y

/-- The part of the actual manifold chart with coordinates in U. -/
def chartPatch (a : BundleSpace I M) (U : Set (Phase E)) : Set (BundleSpace I M) :=
  {y | y ∈ (extChartAt (BundleModel I) a).source ∧ extChartAt (BundleModel I) a y ∈ U}

/-- The ordinary chart flow is used only at existing times with both endpoints in the patch. -/
def chartFlowDomain (D : Set (ℝ × BundleSpace I M)) (φ : ℝ → BundleSpace I M → BundleSpace I M)
    (a : BundleSpace I M) (U : Set (Phase E)) : Set (ℝ × Phase E) :=
  {p | p.2 ∈ U ∧ (p.1, (extChartAt (BundleModel I) a).symm p.2) ∈ D ∧
    φ p.1 ((extChartAt (BundleModel I) a).symm p.2) ∈ chartPatch I a U}

/-- Ordinary cotangent-chart hypotheses on the Hamiltonian and its given flow. -/
structure HamiltonianFlowChart (H : BundleSpace I M → ℝ) (φ : ℝ → BundleSpace I M → BundleSpace I M)
    (D : Set (ℝ × BundleSpace I M)) (P : Set (BundleSpace I M)) (a : BundleSpace I M) where
  region : Set (Phase E)
  open_region : IsOpen region
  center : extChartAt (BundleModel I) a a ∈ region
  target : region ⊆ (extChartAt (BundleModel I) a).target
  inDomain : ∀ x ∈ region, (extChartAt (BundleModel I) a).symm x ∈ P
  X : Phase E → Phase E
  field : DifferentiableOn ℝ X region
  energy : ContDiffOn ℝ 1 (H ∘ (extChartAt (BundleModel I) a).symm) region
  hamilton : ∀ x ∈ region, HasFDerivAt (H ∘ (extChartAt (BundleModel I) a).symm) (omega (X x)) x
  homogeneous : ∀ x ∈ region, ∀ r : ℝ, 0 < r →
    (H ∘ (extChartAt (BundleModel I) a).symm) (x.1, r • x.2) =
    (H ∘ (extChartAt (BundleModel I) a).symm) x
  smooth : ∀ p ∈ chartFlowDomain I D φ a region, ContDiffAt ℝ 2 (chartFlow I a φ) p
  ode : ∀ p ∈ chartFlowDomain I D φ a region, HasDerivAt (fun s => chartFlow I a φ (s, p.2))
    (X (chartFlow I a φ p)) p.1

variable [IsManifold I (1 + 1) M] [I.Boundaryless]
  {P : Set (BundleSpace I M)} {D : Set (ℝ × BundleSpace I M)}
  {φ : ℝ → BundleSpace I M → BundleSpace I M} {H : BundleSpace I M → ℝ}

omit [IsManifold I (1 + 1) M] [I.Boundaryless] in
private theorem open_chartPatch (a : BundleSpace I M) {U : Set (Phase E)} (hU : IsOpen U) :
    IsOpen (chartPatch I a U) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  filter_upwards [(isOpen_extChartAt_source (I := BundleModel I) a).mem_nhds hy.1,
    (continuousAt_extChartAt' hy.1) (hU.mem_nhds hy.2)] with _ h₁ h₂
  exact ⟨h₁, h₂⟩

omit [IsManifold I (1 + 1) M] [I.Boundaryless] in
private theorem open_chartFlowDomain (F : LocalFlowOn I P D φ) {a : BundleSpace I M}
    (N : HamiltonianFlowChart I H φ D P a) : IsOpen (chartFlowDomain I D φ a N.region) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  let c := extChartAt (BundleModel I) a
  have cont : ContinuousAt (fun v : ℝ × Phase E => (v.1, c.symm v.2)) p :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt_symm'' (N.target hp.1)).comp continuousAt_snd)
  have cf : ContinuousAt (fun q : ℝ × BundleSpace I M => φ q.1 q.2) (p.1, c.symm p.2) :=
    F.continuous.continuousAt (F.open_domain.mem_nhds hp.2.1)
  have mapped := cf.comp_of_eq cont rfl
  filter_upwards [continuousAt_snd (N.open_region.mem_nhds hp.1),
    cont (F.open_domain.mem_nhds hp.2.1), mapped ((open_chartPatch I a N.open_region).mem_nhds hp.2.2)]
    with _ h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

omit [I.Boundaryless] in
/-- Derive the Liouville identity along any existing finite positive-time segment.
Open time charts come from the actual trajectory. Compactness also makes the
neighborhood in the ordinary equation uniform over each closed subinterval. -/
theorem pullback_of_local_hamiltonian_flow (F : LocalFlowOn I P D φ)
    (charts : ∀ a ∈ P, Nonempty (HamiltonianFlowChart I H φ D P a))
    (dH : ∀ y ∈ P, MDifferentiableAt (BundleModel I) 𝓘(ℝ, ℝ) H y)
    {z : BundleSpace I M} (hz : z ∈ P) {T : ℝ} (hT : 0 ≤ T) (valid : (T, z) ∈ D) :
    FlowPullbackAt I H (φ T) T z := by
  classical
  let N (j : P) := (charts j.val j.property).some
  let c (j : P) := extChartAt (BundleModel I) j.val
  let patch (j : P) := chartPatch I j.val (N j).region
  let path (b : Icc 0 T) := φ b z
  have split (b : Icc 0 T) := F.split z hz T valid b b.property
  have path_cont : Continuous path := by
    apply continuous_iff_continuousAt.mpr
    intro b
    have cf : ContinuousAt (fun q : ℝ × BundleSpace I M => φ q.1 q.2) (b, z) :=
      F.continuous.continuousAt (F.open_domain.mem_nhds (split b).1)
    exact cf.comp_of_eq (continuousAt_subtype_val.prodMk continuousAt_const) rfl
  let cover (j : P) := path ⁻¹' patch j
  have covers : univ ⊆ ⋃ j : P, cover j := by
    intro b _
    let j : P := ⟨path b, (split b).2.1⟩
    exact mem_iUnion.mpr ⟨j, mem_extChartAt_source (path b), (N j).center⟩
  have rest (a b : Icc 0 T) (hab : a ≤ b) :=
    F.split z hz b (split b).1 a ⟨a.property.1, hab⟩
  have init : φ 0 =ᶠ[𝓝 z] id := by
    filter_upwards [F.open_phase.mem_nhds hz] with y hy
    exact F.initial y hy
  refine flowPullback_of_c2_hamiltonian_atlas I H φ z hT cover
    (fun j => (open_chartPatch I _ (N j).open_region).preimage path_cont) covers
    init ?_
    (fun b => dH _ (split b).2.1) (fun a b hab => F.spatial _ _ (rest a b hab).2.2.1)
    Subtype.val (fun j => (N j).region) (fun j => (N j).X) (fun j => (N j).open_region)
    (fun j => (N j).field) (fun _ _ hp => hp.1) (fun j => (N j).hamilton) (fun j => (N j).homogeneous) ?_
  · intro a b hab
    have near : ∀ᶠ y in 𝓝 z, ((b : ℝ), y) ∈ D :=
      (continuousAt_const.prodMk continuousAt_id) (F.open_domain.mem_nhds (split b).1)
    filter_upwards [near, F.open_phase.mem_nhds hz] with y hy hyP
    exact (F.split y hyP b hy a ⟨a.property.1, hab⟩).2.2.2.symm
  · intro j a b hab hsub
    let x := c j (path a)
    have start : path a ∈ patch j := hsub (left_mem_Icc.mpr hab)
    have inv : (c j).symm x = path a := (c j).left_inv start.1
    let S := Icc 0 ((b : ℝ) - a)
    let good := chartFlowDomain I D φ j.val (N j).region
    have onCurve (s : ℝ) (hs : s ∈ S) : (s, x) ∈ good := by
      obtain ⟨hs0, hsb⟩ := hs
      let u : Icc 0 T := ⟨(a : ℝ) + s, by constructor <;> linarith [a.property.1, b.property.2]⟩
      have hau : a ≤ u := by change (a : ℝ) ≤ a + s; linarith
      have hub : u ≤ b := by change (a : ℝ) + s ≤ b; linarith
      have delta : (u : ℝ) - a = s := by dsimp [u]; ring
      have rela := (rest a u hau).2.2
      rw [delta] at rela
      refine ⟨start.2, ?_, ?_⟩
      · change (s, (c j).symm x) ∈ D
        rw [inv]; exact rela.1
      · change φ s ((c j).symm x) ∈ patch j
        rw [inv, rela.2]; exact hsub ⟨hau, hub⟩
    have tube : S ×ˢ {x} ⊆ good := by
      rintro ⟨s, y⟩ ⟨hs, hy⟩
      have eq : y = x := Set.mem_singleton_iff.mp hy
      exact eq.symm ▸ onCurve s hs
    obtain ⟨_, V, _, hV, hS, hxV, sub⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton (open_chartFlowDomain I F (N j)) tube
    refine ⟨?_, ?_, fun s hs => (N j).smooth _ (onCurve s hs)⟩
    · filter_upwards [(N j).open_region.mem_nhds start.2] with y hy
      exact (congrArg (c j) (F.initial _ ((N j).inDomain _ hy))).trans ((c j).right_inv ((N j).target hy))
    · filter_upwards [hV.mem_nhds (hxV (mem_singleton x))] with y hy
      intro s hs
      have g : (s, y) ∈ good := sub ⟨hS hs, hy⟩
      exact ⟨g.2.2.2, (N j).ode (s,y) g⟩

/-- If every orbit is periodic or stationary, a degree-zero Hamiltonian with a given
local C² Hamiltonian flow is locally constant on its phase domain. The nonstationary
alternative is expressed by one actual positive return; the stationary alternative
uses only the times for which that orbit is defined. -/
theorem locallyConstant_of_periodic_or_stationary (F : LocalFlowOn I P D φ)
    (charts : ∀ a ∈ P, Nonempty (HamiltonianFlowChart I H φ D P a))
    (orbits : ∀ y ∈ P, (∃ t : ℝ, 0 < t ∧ (t, y) ∈ D ∧ φ t y = y) ∨
      (∀ t : ℝ, (t, y) ∈ D → φ t y = y)) :
    IsLocallyConstant (fun y : P => H y) := by
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have dH (a : BundleSpace I M) (ha : a ∈ P) : MDifferentiableAt (BundleModel I) 𝓘(ℝ, ℝ) H a := by
    obtain ⟨N⟩ := charts a ha
    let c := extChartAt (BundleModel I) a
    have dcoord : DifferentiableAt ℝ (H ∘ c.symm) (c a) :=
      (N.energy.contDiffAt (N.open_region.mem_nhds N.center)).differentiableAt one_ne_zero
    have dchart : MDifferentiableAt (BundleModel I) 𝓘(ℝ, Phase E) c a :=
      mdifferentiableAt_extChartAt (mem_chart_source _ _)
    apply (dcoord.mdifferentiableAt.comp a dchart).congr_of_eventuallyEq
    filter_upwards [(isOpen_extChartAt_source (I := BundleModel I) a).mem_nhds (mem_extChartAt_source a)] with b hb
    exact (congrArg H (c.left_inv hb)).symm
  apply locallyConstant_of_periodic_returns I _ dH
    (fun y hy t ht valid _ => pullback_of_local_hamiltonian_flow I F charts dH hy ht.le valid)
  · intro y hy
    rcases orbits y hy with periodic | fixed
    · exact periodic
    · have near : ∀ᶠ t : ℝ in 𝓝 0, (t, y) ∈ D :=
        (continuousAt_id.prodMk continuousAt_const) (F.open_domain.mem_nhds (F.initial_time y hy))
      have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht, existsAt⟩ := (pos.and (near.filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨t, ht, existsAt, fixed t existsAt⟩
  · intro a ha
    obtain ⟨N⟩ := charts a ha
    refine ⟨⟨N.region, N.open_region, N.center, N.target, N.inDomain, N.X,
      N.energy, N.hamilton, N.homogeneous, ?_⟩⟩
    intro x hx t _ valid ret
    let c := extChartAt (BundleModel I) a
    have hx' := N.target hx
    have within : (t, x) ∈ chartFlowDomain I D φ a N.region := by
      refine ⟨hx, valid, ?_⟩
      rw [ret]
      exact ⟨c.map_target hx', (c.right_inv hx').symm ▸ hx⟩
    have vel := N.ode (t, x) within
    have actual : chartFlow I a φ (t, x) = x := (congrArg c ret).trans (c.right_inv hx')
    rw [actual] at vel
    exact ⟨(N.smooth _ within).differentiableAt two_ne_zero, vel⟩

end Taghavi.Cotangent
