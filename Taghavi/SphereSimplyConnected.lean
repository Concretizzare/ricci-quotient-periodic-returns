module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # The unit sphere of a real inner product space of dimension `≥ 3` is simply connected

`simplyConnectedSpace_sphere`. Proof, with no van Kampen:

1. **Weierstrass**: a loop `γ` is uniformly within `1` of a differentiable `P : ℝ → E` with the
   same endpoints (`exists_near`).
2. **Radial homotopy**: `H(τ,t) = N(γ t + τ (P t - γ t))`, `N v = ‖v‖⁻¹ v`, never divides by `0`,
   so `γ ≃ N ∘ P` rel endpoints (`homotopic_normPath`).
3. **Easy Sard**: the cone `(r,t) ↦ r • P t` goes from `ℝ²` to `E` with `dim E ≥ 3`, so its
   complement is dense (`Differentiable.dense_compl_range_of_finrank_lt_finrank`). A point `w`
   off the cone gives `z = N w` off `N ∘ P` (`exists_avoid`).
4. `sphere ∖ {z}` is homeomorphic to `(ℝ ∙ z)ᗮ` by stereographic projection, hence simply
   connected (`isSimplyConnected_compl_singleton`).
-/

@[expose] public section
noncomputable section

namespace Taghavi.Sphere
open Set Metric Polynomial Module
open scoped unitInterval RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "S" => sphere (0 : E) 1

omit [InnerProductSpace ℝ E] in
theorem norm_coe_sphere (x : S) : ‖(x : E)‖ = 1 := by simp

theorem norm_inv_smul_mem {v : E} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ S := by
  simp [norm_smul, hv]

/-! ## 4. The sphere minus a point -/

theorem isSimplyConnected_compl_singleton (z : S) : IsSimplyConnected ({z}ᶜ : Set S) := by
  have hv : ‖(z : E)‖ = 1 := norm_coe_sphere z
  let φ := stereographic hv
  have ht : SimplyConnectedSpace φ.target := by
    rw [stereographic_target hv]
    exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace
  have hs : SimplyConnectedSpace φ.source :=
    φ.toHomeomorphSourceTarget.toHomotopyEquiv.simplyConnectedSpace
  rw [stereographic_source hv] at hs
  exact hs

/-! ## 2. Normalized paths and the radial homotopy -/

/-- The path `t ↦ N (P t)` on the sphere. -/
def normPath {x y : S} (P : I → E) (hP : Continuous P) (hne : ∀ t, P t ≠ 0)
    (h0 : P 0 = x) (h1 : P 1 = y) : Path x y where
  toFun t := ⟨‖P t‖⁻¹ • P t, norm_inv_smul_mem (hne t)⟩
  continuous_toFun :=
    ((hP.norm.inv₀ fun t => norm_ne_zero_iff.mpr (hne t)).smul hP).subtype_mk _
  source' := Subtype.ext (by simp [h0])
  target' := Subtype.ext (by simp [h1])

theorem ne_zero_of_near {a d : E} (ha : ‖a‖ = 1) (hd : ‖d‖ < 1) {τ : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) : a + τ • d ≠ 0 := by
  intro h
  have : ‖a‖ ≤ τ * ‖d‖ := by
    rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_smul, Real.norm_of_nonneg h0]
  nlinarith [norm_nonneg d]

theorem homotopic_normPath {x y : S} (γ : Path x y) (P : I → E) (hP : Continuous P)
    (h0 : P 0 = x) (h1 : P 1 = y) (hnear : ∀ t, ‖P t - γ t‖ < 1) :
    ∃ hne : ∀ t, P t ≠ 0, γ.Homotopic (normPath P hP hne h0 h1) := by
  have hne' : ∀ τ t : I, (γ t : E) + (τ : ℝ) • (P t - γ t) ≠ 0 := fun τ t =>
    ne_zero_of_near (norm_coe_sphere _) (hnear t) τ.2.1 τ.2.2
  have hne : ∀ t, P t ≠ 0 := fun t => by
    simpa using hne' 1 t
  refine ⟨hne, ⟨?_⟩⟩
  have hc : Continuous fun p : I × I => (γ p.2 : E) + (p.1 : ℝ) • (P p.2 - γ p.2) := by fun_prop
  exact
    { toFun := fun p => ⟨‖(γ p.2 : E) + (p.1 : ℝ) • (P p.2 - γ p.2)‖⁻¹ •
          ((γ p.2 : E) + (p.1 : ℝ) • (P p.2 - γ p.2)), norm_inv_smul_mem (hne' p.1 p.2)⟩
      continuous_toFun :=
        ((hc.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hne' p.1 p.2)).smul hc).subtype_mk _
      map_zero_left := fun t => Subtype.ext (by simp)
      map_one_left := fun t => Subtype.ext (by simp [normPath])
      prop' := by
        rintro τ t (rfl | rfl)
        · exact Subtype.ext (by simp [h0])
        · exact Subtype.ext (by simp [h1]) }

/-! ## 3. Avoiding a point -/

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem exists_avoid (hE : 2 < finrank ℝ E) (P : ℝ → E) (hP : Differentiable ℝ P) :
    ∃ z : S, ∀ t, (hP0 : P t ≠ 0) → (⟨‖P t‖⁻¹ • P t, norm_inv_smul_mem hP0⟩ : S) ≠ z := by
  let f : ℝ × ℝ → E := fun p => p.1 • P p.2
  have hf : Differentiable ℝ f := differentiable_fst.smul (hP.comp differentiable_snd)
  have hdim : finrank ℝ (ℝ × ℝ) < finrank ℝ E := by
    rw [finrank_prod, finrank_self]; omega
  obtain ⟨w, hw⟩ := (hf.dense_compl_range_of_finrank_lt_finrank hdim).nonempty
  have hw0 : w ≠ 0 := fun h => hw ⟨(0, 0), by simp [f, h]⟩
  refine ⟨⟨‖w‖⁻¹ • w, norm_inv_smul_mem hw0⟩, fun t hP0 h => hw ⟨(‖w‖ * ‖P t‖⁻¹, t), ?_⟩⟩
  have h' : ‖P t‖⁻¹ • P t = ‖w‖⁻¹ • w := congrArg Subtype.val h
  simp only [f]
  rw [mul_smul, h', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0), one_smul]

/-! ## 1. Weierstrass approximation with fixed endpoints -/

theorem exists_near (hE : 0 < finrank ℝ E) {x y : S} (γ : Path x y) :
    ∃ P : ℝ → E, Differentiable ℝ P ∧ P 0 = x ∧ P 1 = y ∧ ∀ t : I, ‖P t - γ t‖ < 1 := by
  let b := stdOrthonormalBasis ℝ E
  let n := finrank ℝ E
  set ε : ℝ := 1 / (4 * n) with hε
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hE
  have hε0 : 0 < ε := by positivity
  let g : ℝ → E := fun t => γ.extend t
  have hg : Continuous g := continuous_subtype_val.comp γ.continuous_extend
  choose p hp using fun i => exists_polynomial_near_of_continuousOn 0 1
    (fun t => ⟪b i, g t⟫) (continuous_const.inner hg).continuousOn ε hε0
  let Q : ℝ → E := fun t => ∑ i, (p i).eval t • b i
  have hQ : Differentiable ℝ Q :=
    Differentiable.fun_sum fun i _ => (Polynomial.differentiable (p i)).smul_const (b i)
  have hQg : ∀ t ∈ Icc (0 : ℝ) 1, ‖Q t - g t‖ < n * ε := by
    intro t ht
    have e : Q t - g t = ∑ i, ((p i).eval t - ⟪b i, g t⟫) • b i := by
      conv_lhs => rw [← b.sum_repr' (g t)]
      simp only [Q, sub_smul, Finset.sum_sub_distrib]
    rw [e]
    calc ‖∑ i, ((p i).eval t - ⟪b i, g t⟫) • b i‖
        ≤ ∑ i, ‖((p i).eval t - ⟪b i, g t⟫) • b i‖ := norm_sum_le _ _
      _ < ∑ _i : Fin n, ε := by
        apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hE⟩⟩)
        intro i _
        rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]
        exact hp i t ht
      _ = n * ε := by simp
  let P : ℝ → E := fun t => Q t + (1 - t) • ((x : E) - Q 0) + t • ((y : E) - Q 1)
  have g0 : g 0 = x := by simp [g]
  have g1 : g 1 = y := by simp [g]
  have hPd : Differentiable ℝ P :=
    (hQ.add ((differentiable_const _ |>.sub differentiable_id).smul_const _)).add
      (differentiable_id.smul_const _)
  refine ⟨P, hPd, by simp [P], by simp [P], fun t => ?_⟩
  have ht := t.2
  have e : P t - γ t = (Q t - g t) + (1 - (t : ℝ)) • (g 0 - Q 0) + (t : ℝ) • (g 1 - Q 1) := by
    simp only [P, g0, g1, g, Path.extend_extends']
    abel
  rw [e]
  have h0 := hQg 0 (by simp)
  have h1 := hQg 1 (by simp)
  rw [← norm_neg, neg_sub] at h0 h1
  have ht0 : 0 ≤ (t : ℝ) := ht.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := by linarith [ht.2]
  calc ‖(Q t - g t) + (1 - (t : ℝ)) • (g 0 - Q 0) + (t : ℝ) • (g 1 - Q 1)‖
      ≤ ‖Q t - g t‖ + (1 - (t : ℝ)) * ‖g 0 - Q 0‖ + (t : ℝ) * ‖g 1 - Q 1‖ := by
        refine (norm_add₃_le).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0, Real.norm_of_nonneg ht1]
    _ < n * ε + (1 - (t : ℝ)) * (n * ε) + (t : ℝ) * (n * ε) := by
        have := hQg t ht
        nlinarith [norm_nonneg (g 0 - Q 0), norm_nonneg (g 1 - Q 1)]
    _ = 1 / 2 := by rw [hε]; field_simp; ring
    _ < 1 := by norm_num

/-! ## The theorem -/

theorem simplyConnectedSpace_sphere (hE : 2 < finrank ℝ E) : SimplyConnectedSpace S := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere ?_ 0 zero_le_one),
    fun x γ => ?_⟩
  · rw [← finrank_eq_rank]; exact_mod_cast (by omega : 1 < finrank ℝ E)
  obtain ⟨P, hPd, h0, h1, hnear⟩ := exists_near (by omega) γ
  obtain ⟨hne, hγ⟩ := homotopic_normPath γ (fun t : I => P t) (hPd.continuous.comp
    continuous_subtype_val) h0 h1 hnear
  obtain ⟨z, hz⟩ := exists_avoid hE P hPd
  obtain ⟨-, h⟩ := isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp
    (isSimplyConnected_compl_singleton z)
  obtain ⟨F, -⟩ := h x (normPath _ _ hne h0 h1) fun t => hz t (hne t)
  exact hγ.trans ⟨F⟩

/-- **`π₁(S²) = 1`** for the concrete `S² ⊆ ℝ³` used by the covering. -/
theorem simplyConnectedSpace_sphere_three :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  simplyConnectedSpace_sphere (by simp)

end Taghavi.Sphere
