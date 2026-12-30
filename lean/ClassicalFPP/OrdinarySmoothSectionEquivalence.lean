import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryInductionSmoothSections

/-! Evaluation of normalized sections on the compact subgroup. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP.CompactSections Langlands.RealCoveringGroups Representation WithConv
open scoped ContDiff Manifold

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]



variable {D G ED EK EG HD HK HG V : Type*} [Group D] [Group G]
  [NormedAddCommGroup ED] [NormedSpace ℝ ED]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace D] [TopologicalSpace G]
  [TopologicalSpace HD] [TopologicalSpace HK] [TopologicalSpace HG]
  {ID : ModelWithCorners ℝ ED HD} {IK : ModelWithCorners ℝ EK HK} {IG : ModelWithCorners ℝ EG HG}
  [ChartedSpace HD D] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- The smooth section equivalence with its prescribed evaluation at
each compact translate, expressed in terms of the linear coefficient map. -/
abbrev HasNormalizedSectionEquivalence
    (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation] (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} M)
    {K : Type u} [Group K] (ε : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (p : D →* G) (k : K →* G) (σ : Representation ℂ D V) (a : Z.V →ₗ[ℂ] V) : Prop :=
    let S := (N.parameterFunctor χ P.preservesBracket).obj Z
    let π : Representation ℂ K S.V := (pointRepresentation S.coaction).comp ε
    let W := smoothCompactFiniteSections (IG := IG) p k σ
    ∃ e : Representation.Equiv π W.toRepresentation,
      ∀ z w, (e z).val.val (k w) =
        a (N.parameterEvaluation P.preservesBracket χ Z (π w z))

/-- The prescribed equivalence follows from the compact picture by
extension of the section along the real parabolic. -/
theorem normalizedSectionEquivalence_of_picture (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation] (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} M)
    {C : Type*} [Group C] {K : Type u} [Group K] [TopologicalSpace K] [ChartedSpace HK K]
    (i : C →* K) (ε : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) (η : C →* WithConv (B →ₐ[ℂ] ℂ))
    (hbase : P.HasSmoothCompactPicture M N χ Z IK i ε η)
    (p : D →* G) (k : K →* G) (j : C →* D)
    (hcomm : ∀ c, p (j c) = k (i c))
    (σ : Representation ℂ D V)
    (hC : ∀ (a : D) (w : K), p a = k w → ∃ c, j c = a ∧ i c = w)
    (hk : ContMDiff IK IG ∞ k)
    (hσ : ∀ v ∈ kFiniteVectors (σ.comp j), ContMDiff ID 𝓘(ℝ, V) ∞ (fun a : D ↦ σ a v))
    (hfac : LieGroups.Manifold.HasContMDiffLocalSections (ID.prod IK) IG ∞
      (fun w : D × K ↦ p w.1 * k w.2))
    (a : IntertwiningMap ((pointRepresentation Z.coaction).comp η) (σ.comp j))
    (ha : Function.Injective a)
    (hfin : ∀ w ∈ kFiniteVectors (σ.comp j), ∃ z, a z = w) :
    P.HasNormalizedSectionEquivalence (IG := IG) M N χ Z ε p k σ a.toLinearMap :=
  smooth_sections_of_normalized_picture (ID := ID) (IG := IG) (IK := IK) P M N χ Z i ε η hbase
    p k j hcomm σ hC hk hσ hfac a ha hfin

end ClassicalFPP.CartanPair
