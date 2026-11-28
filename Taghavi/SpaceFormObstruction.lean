import Taghavi.SphereGap
import Taghavi.CoverBridge
import DifferentialGeometry.Geometry.Metric.UniversalCover.Compact
import DifferentialGeometry.Geometry.Metric.UniversalCover.Flat
import DifferentialGeometry.Geometry.Hyperbolic.UniversalCover
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Cross
import DifferentialGeometry.Topology.Manifold.ModelWithCorners

/-! A constant-curvature metric on the sphere–circle product leads to a contradiction. -/

noncomputable section

namespace Taghavi.SpaceFormObstruction

open Bundle Manifold Metric
open scoped Bundle Manifold ContDiff
open TaghaviTarget NoEinsteinRoute ProductLift ProductTransfer
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "ProductChart" => ProdModel 2 1
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

local instance : NeZero (Module.finrank ℝ (Model 2 1)) := ⟨by rw [finrank_model]; decide⟩

local instance : ConnectedSpace (sphere (0 : ℝ²) 1) :=
  isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      0 zero_le_one)

local instance : Inhabited S2S1 := ⟨Classical.choice inferInstance⟩

private theorem locallyPathConnectedManifold
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (J : ModelWithCorners ℝ E H) [J.Boundaryless] :
    LocallyPathConnectedSpace M := by
  let : LocallyPathConnectedSpace H := J.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H M

local instance : LocallyPathConnectedSpace S2S1 := locallyPathConnectedManifold ProductChart
local instance : SemilocallySimplyConnectedSpace S2S1 :=
  manifold_semilocallySimplyConnectedSpace (I := ProductChart)

private theorem explicitCoverComparison :
    Nonempty ((S2 × ℝ) ≃ₜ UniversalCover S2S1) := by
  let : SimplyConnectedSpace S2 := SphereGap.sphereSimplyConnected
  let : SimplyConnectedSpace (S2 × ℝ) := simplyConnected_prod_real
  let : LocallyPathConnectedSpace S2 := locallyPathConnectedManifold (𝓡 2)
  let : LocallyPathConnectedSpace (UniversalCover S2S1) := locallyPathConnectedManifold ProductChart
  let : PathConnectedSpace S2S1 := PathConnectedSpace.of_locallyPathConnectedSpace
  let x₀ : S2 × ℝ := (Classical.choice inferInstance, 0)
  let y₀ : UniversalCover S2S1 := ⟨cover x₀, ⟦PathConnectedSpace.somePath default (cover x₀)⟧⟩
  exact CoverBridge.exists_homeomorph_of_simplyConnectedCovers isCoveringMap_cover
    UniversalCover.proj_isCoveringMap (x₀ := x₀) (y₀ := y₀) rfl

private theorem obstruction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    (hrank : 1 < Module.rank ℝ V) (h : Nonempty (UniversalCover S2S1 ≃ₜ V)) : False := by
  obtain ⟨f⟩ := explicitCoverComparison
  obtain ⟨e⟩ := h
  exact (compact_prod_real_not_homeomorph (S := S2) hrank).false (f.trans e)

private theorem homeomorph_euclidean_of_negative
    (g : SmoothRiemannianMetric ProductChart S2S1) (κ : ℝ) (hκ : κ < 0)
    (hsec : ∀ (x : S2S1) (v w : TangentSpace ProductChart x),
      metricRm04StandardAt g x v w w v =
        κ * (g.inner x v v * g.inner x w w - g.inner x v w * g.inner x v w)) :
    Nonempty (UniversalCover S2S1 ≃ₜ E₃) := by
  let e : Model 2 1 ≃L[ℝ] E₃ := ContinuousLinearEquiv.ofFinrankEq
    (finrank_model.trans finrank_euclideanSpace_fin.symm)
  let J := ModelWithCorners.transContinuousLinearEquiv ProductChart e
  let φ : S2S1 ≃ₘ⟮J, ProductChart⟯ S2S1 :=
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv ProductChart S2S1 e).symm
  let g' := Diffeomorph.pullbackMetricCross g φ
  have hs' (x : S2S1) (v w : TangentSpace J x) :
      metricRm04StandardAt g' x v w w v =
        κ * (g'.inner x v v * g'.inner x w w - g'.inner x v w * g'.inner x v w) := by
    simpa only [g', Diffeomorph.pullbackMetricCross_inner,
      metricRm04Standard_pullbackCross] using
      hsec (φ x) (mfderiv J ProductChart φ x v) (mfderiv J ProductChart φ x w)
  let hg' := RiemannianMetricComplete.of_compact g'
  let gN := scaleMetric (-κ) (neg_pos.mpr hκ) g'
  let ĝ := UniversalCover.liftedMetric (I := J) gN
  let hĝ : RiemannianMetricComplete ĝ := UniversalCover.liftedMetric_complete gN (hg'.scaleMetric _ _)
  let : SecondCountableTopology (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))) :=
    ModelWithCorners.secondCountableTopology J
  let : SecondCountableTopology S2S1 := ChartedSpace.secondCountable_of_sigmaCompact
      (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))) S2S1
  let : TopologicalSpace.MetrizableSpace (UniversalCover S2S1) :=
    Manifold.metrizableSpace J (UniversalCover S2S1)
  let : T3Space (UniversalCover S2S1) := inferInstance
  let : RiemannianBundle (TangentSpace J : UniversalCover S2S1 → Type _) :=
    ⟨ĝ.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E₃ (TangentSpace J : UniversalCover S2S1 → Type _) :=
    ⟨⟨ĝ.inner, ĝ.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace (UniversalCover S2S1) := EMetricSpace.ofRiemannianMetric J (UniversalCover S2S1)
  let : PseudoEMetricSpace (UniversalCover S2S1) :=
    (EMetricSpace.ofRiemannianMetric J (UniversalCover S2S1)).toPseudoEMetricSpace
  let : CompleteSpace (UniversalCover S2S1) := hĝ.complete
  let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace J (UniversalCover.basePoint (X := S2S1))) :=
    (stdOrthonormalBasis ℝ (TangentSpace J (UniversalCover.basePoint (X := S2S1)))).reindex
      (finCongr finrank_euclideanSpace_fin)
  let iso := Hyperbolic.normalizedUniversalCoverIsometryEquiv g' hg' κ hκ default hs' b.repr.symm
  exact ⟨iso.toHomeomorph.symm.trans Hyperboloid.spaceHomeomorph⟩

/-- The topology of the sphere–circle product rules out every space-form metric. -/
theorem no_spaceFormMetric (g : SmoothRiemannianMetric ProductChart S2S1) (κ : ℝ)
    (hRm : ∀ (x : S2S1) (a b k d : TangentSpace ProductChart x),
      metricRm04StandardAt g x a b k d =
        κ * (g.inner x b k * g.inner x a d - g.inner x a k * g.inner x b d)) : False := by
  have hsec (x : S2S1) (v w : TangentSpace ProductChart x) :
      metricRm04StandardAt g x v w w v =
        κ * (g.inner x v v * g.inner x w w - g.inner x v w * g.inner x v w) := by
    rw [hRm, g.symm x w v, mul_comm (g.inner x w w)]
  rcases lt_trichotomy κ 0 with hneg | hzero | hpos
  · exact obstruction rank_three (homeomorph_euclidean_of_negative g κ hneg hsec)
  · subst κ
    have hflat (x : S2S1) (a b c : TangentSpace ProductChart x) : riemannOp (LeviCivita g) x a b c = 0 := by
      rw [riemannOp_of_rm g x 0 (hRm x), zero_smul]
    obtain ⟨_, φ, _⟩ := UniversalCover.hasEuclideanUniversalCover_of_riemannOp_eq_zero g
      (RiemannianMetricComplete.of_compact g) hflat
    have hdim : 1 < Module.rank ℝ (Model 2 1) := by
      rw [← Module.finrank_eq_rank, finrank_model]
      norm_num
    exact obstruction hdim ⟨φ.toHomeomorph.symm⟩
  · have hpositive : HasPositiveSectionalCurvature g := by
      intro x v w hvw
      rw [hsec, ← pow_two]
      exact mul_pos hpos (gram_determinant_pos g x v w hvw)
    let : CompactSpace (UniversalCover S2S1) :=
      universalCover_compactSpace_of_positiveSectional g hpositive (by rw [finrank_model]; decide)
    obtain ⟨f⟩ := explicitCoverComparison
    exact not_compactSpace_sphere_prod_real f.symm.compactSpace

end Taghavi.SpaceFormObstruction
