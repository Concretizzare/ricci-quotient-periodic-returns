import DifferentialGeometry.Topology.Covering.CoveringMap

/-! Uniqueness of a simply connected covering, with its topology. -/

noncomputable section

namespace Taghavi.CoverBridge

theorem exists_homeomorph_of_simplyConnectedCovers
    {B X Y : Type*} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {p : X → B} {q : Y → B} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {x₀ : X} {y₀ : Y} (hbase : q y₀ = p x₀) :
    Nonempty (X ≃ₜ Y) := by
  let pcont : C(X, B) := ⟨p, hp.continuous⟩
  let qcont : C(Y, B) := ⟨q, hq.continuous⟩
  obtain ⟨f, ⟨hf₀, hf⟩, _⟩ := hq.existsUnique_continuousMap_lifts pcont x₀ y₀ hbase
  obtain ⟨g, ⟨hg₀, hg⟩, _⟩ := hp.existsUnique_continuousMap_lifts qcont y₀ x₀ hbase.symm
  have hleft : (g : Y → X) ∘ f = id := hp.eq_of_comp_eq
    (g.continuous.comp f.continuous) continuous_id (by
      funext x
      change p (g (f x)) = p x
      exact (congrFun hg (f x)).trans (congrFun hf x)) x₀ (by simpa only [Function.comp_apply, id_eq, hf₀] using hg₀)
  have hright : (f : X → Y) ∘ g = id := hq.eq_of_comp_eq
    (f.continuous.comp g.continuous) continuous_id (by
      funext y
      change q (f (g y)) = q y
      exact (congrFun hf (g y)).trans (congrFun hg y)) y₀ (by simpa only [Function.comp_apply, id_eq, hg₀] using hf₀)
  exact ⟨{
    toFun := f
    invFun := g
    left_inv := congrFun hleft
    right_inv := congrFun hright
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous
  }⟩

end Taghavi.CoverBridge
