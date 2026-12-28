import ClassicalFPP.NormalizedCompactIntegral
import ClassicalFPP.NestedRelativeCompactParabolicDimension
import ClassicalFPP.NestedRelativeInductionFiniteMultiplicity
import ClassicalFPP.RightInductionUpperBoundByProjectiveDimension
import ClassicalFPP.InvariantPairCoordinates
import ClassicalFPP.LieRestrictionProjectivity
import ClassicalFPP.CompactCoalgebraDecomposition
import ClassicalFPP.RationalCompactCompleteReducibility

noncomputable section

set_option maxHeartbeats 750000

set_option quotPrecheck false

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule WithConv ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation] (N : NestedNormalizedParabolicData Q₁ Q₂)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "R" => N.relative
local notation "p" => (R).parabolic
local notation "G" => Q₂.leviPair
local notation "k" => (G).inclusion.range
local notation "c" => ((k).comap (p).incl)
local notation "J" => (((Q₁.q ⊓ Q₂.l) ⊓ P.k) : LieSubalgebra ℂ 𝔤)

private theorem mem_outerTangentRange_iff
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (x : Q₂.l) :
    x ∈ k ↔ (x : 𝔤) ∈ P.k := by
  have hr := parabolic_compactLevi_inclusion_range Q₂ hA
  constructor
  · rintro ⟨D, rfl⟩
    have hx := LinearMap.mem_range_self (Q₂.l.incl.toLinearMap.comp (G).inclusion.toLinearMap) D
    rw [hr] at hx
    exact hx.2
  · intro hx
    have hy : (x : 𝔤) ∈ Q₂.l.toSubmodule ⊓ P.k.toSubmodule := ⟨x.property, hx⟩
    rw [← hr] at hy
    obtain ⟨D, hD⟩ := hy
    exact ⟨D, Subtype.ext hD⟩

/-- Both presentations of the compact relative parabolic identify the
same subalgebra of the full ambient Lie algebra. -/
def relativeCompactParabolicEquiv
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) : c ≃ₗ[ℂ] J where
  toFun x :=
    ⟨x.val.val.val, ⟨⟨le_of_eq N.parabolic_eq x.val.property,
      x.val.val.property⟩,
      (mem_outerTangentRange_iff (Q₂ := Q₂) hA x.val.val).mp x.property⟩⟩
  invFun x := by
    let y : Q₂.l := ⟨x.val, x.property.1.2⟩
    have hy : y ∈ p := by rw [N.parabolic_eq]; exact x.property.1.1
    exact ⟨⟨y, hy⟩, (mem_outerTangentRange_iff (Q₂ := Q₂) hA y).mpr x.property.2⟩
  left_inv _ := Subtype.ext (Subtype.ext (Subtype.ext rfl))
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The quotient by the differentiated fine compact group in the compact
relative parabolic has the specified relative middle dimension. -/
theorem finrank_compactRelativeParabolic_tangentQuotient
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (L : GKCoordinates B₁ c) [L.Presentation]
    (hL : (c).incl.comp L.inclusion = (R).parabolicPair.inclusion) :
    Module.finrank ℂ (c ⧸ L.inclusion.range.toSubmodule) = (R).degree := by
  let E := N.relativeCompactParabolicEquiv hA
  have hE (t : AlgebraicGroupLieAlgebra ℂ B₁) :
      (E (L.inclusion t) : 𝔤) = (Q₁.leviPair.inclusion t : 𝔤) := by
    change Q₂.l.incl ((p).incl ((c).incl (L.inclusion t))) = _
    have hi : (c).incl (L.inclusion t) = (R).parabolicPair.inclusion t :=
      DFunLike.congr_fun hL t
    have hp : (p).incl ((R).parabolicPair.inclusion t) = (R).ambientPair.inclusion t :=
      DFunLike.congr_fun (R).parabolic_inclusion t
    rw [hi, hp, N.relativeAmbient_inclusion_to_ambient]
    exact (DFunLike.congr_fun Q₁.levi_inclusion t).symm
  have hr := parabolic_compactLevi_inclusion_range Q₁ hA
  have hm : L.inclusion.range.toSubmodule.map E.toLinearMap =
      Q₁.l.toSubmodule.comap (J).incl.toLinearMap := by
    ext x
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      change (E (L.inclusion t) : 𝔤) ∈ Q₁.l
      rw [hE]
      exact (Q₁.leviPair.inclusion t).property
    · intro hx
      have hx' : (x : 𝔤) ∈ Q₁.l.toSubmodule ⊓ P.k.toSubmodule := ⟨hx, x.property.2⟩
      rw [← hr] at hx'
      obtain ⟨t, ht⟩ := hx'
      exact ⟨L.inclusion t, ⟨t, rfl⟩, Subtype.ext ((hE t).trans ht)⟩
  exact (Submodule.Quotient.equiv _ _ E hm).finrank_eq.trans (N.finrank_relativeCompactParabolicQuotient hA)

/-- The actual relative right induction vanishes above its middle degree
for every inducing coefficient. -/
theorem relativeRightInduction_isZero_above_degree
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hB₁ : AlgebraicPointsSeparate B₁) (hB₂ : AlgebraicPointsSeparate B₂)
    (l₁ : WithConv (B₁ →ₗ[ℂ] ℂ)) (hl₁ : CompactHecke.IsLeftIntegral l₁) (h₁ : l₁ 1 = 1)
    (l₂ : WithConv (B₂ →ₗ[ℂ] ℂ)) (hl₂ : CompactHecke.IsLeftIntegral l₂) (h₂ : l₂ 1 = 1)
    (Z : Representations.{u} Q₁.leviPair) (n : ℕ) (hn : (R).degree < n) :
    IsZero (((R).rightInductionFunctor Q₂.levi_preservesBracket n).obj Z) := by
  let r := (R).compact
  have hQi : Q₂.l.incl.comp (R).ambientPair.inclusion = Q₁.ambientPair.inclusion :=
    LieHom.ext N.relativeAmbient_inclusion_to_ambient
  have hQa := N.relativeAmbient_adjoint_to_ambient
  have hQd := GKCoordinates.subpair_adjoint_differential Q₂.l.incl (show Function.Injective Q₂.l.incl from Subtype.val_injective)
    hQi hQa Q₁.ambient_adjoint_differential
  have hQc := GKCoordinates.subpair_inclusion_conjugateTangent Q₂.l.incl Subtype.val_injective hQi hQa
    (Q₁.ambientPair.inclusion_conjugateTangent Q₁.ambient_preservesBracket
      Q₁.ambient_adjoint_differential (LieAlgebra.center_eq_bot («R» := ℂ) (L := 𝔤)))
  have hGc := GKCoordinates.subpair_inclusion_conjugateTangent Q₂.l.incl (show Function.Injective Q₂.l.incl from Subtype.val_injective)
    Q₂.levi_inclusion Q₂.levi_adjoint
    (Q₂.ambientPair.inclusion_conjugateTangent Q₂.ambient_preservesBracket
      Q₂.ambient_adjoint_differential (LieAlgebra.center_eq_bot («R» := ℂ) (L := 𝔤)))
  let K := (G).tangentImagePair hB₂ hGc
  let M := coordinateRestrictedPair K r.coordinate
  let s := coordinatePairRestriction K r.coordinate
  have hKi := (G).tangentImagePair_inclusion hB₂ hGc
  have hKa := (G).tangentImagePair_adjoint hB₂ hGc
  have hMi := (G).tangentImagePair_restrict_inclusion hB₂ hGc r
  have hMa := (G).tangentImagePair_restrict_adjoint hB₂ hGc r
  have hK := EnvelopingCoaction.preservesBracket_of_injective _ _ Q₂.levi_preservesBracket
    (k).incl Subtype.val_injective hKa
  have hM := EnvelopingCoaction.preservesBracket_of_injective _ _ (R).ambient_bracket
    (k).incl Subtype.val_injective hMa
  have hPp := EnvelopingCoaction.preservesBracket_of_injective _ _ (R).ambient_bracket
    (p).incl Subtype.val_injective (R).parabolic_adjoint
  have hPpc := GKCoordinates.subpair_inclusion_conjugateTangent (p).incl (show Function.Injective (p).incl from Subtype.val_injective)
    (R).parabolic_inclusion (R).parabolic_adjoint hQc
  have hci (t : AlgebraicGroupLieAlgebra ℂ B₁) : (R).parabolicPair.inclusion t ∈ c := by
    change (p).incl ((R).parabolicPair.inclusion t) ∈ k
    have hp : (p).incl ((R).parabolicPair.inclusion t) = (R).ambientPair.inclusion t :=
      DFunLike.congr_fun (R).parabolic_inclusion t
    have hm : (k).incl (M.inclusion t) = (R).ambientPair.inclusion t :=
      DFunLike.congr_fun hMi t
    rw [hp, ← hm]
    exact (M.inclusion t).property
  have hca (b : B₁ →ₐ[ℂ] ℂ) (x : p) (hx : x ∈ c) :
      atPoint b (R).parabolicPair.adjoint x ∈ c := by
    let y : k := ⟨(p).incl x, hx⟩
    have hp := atPoint_natural b (p).incl.toLinearMap (R).parabolic_adjoint x
    have hk := atPoint_natural b (k).incl.toLinearMap hMa y
    have he : (p).incl (atPoint b (R).parabolicPair.adjoint x) =
        (k).incl (atPoint b M.adjoint y) := hp.symm.trans hk
    change (p).incl (atPoint b (R).parabolicPair.adjoint x) ∈ k
    rw [he]
    exact (atPoint b M.adjoint y).property
  let L := invariantSubalgebraPair (R).parabolicPair (c) hB₁ hci hca
  have hLi : (c).incl.comp L.inclusion = (R).parabolicPair.inclusion := rfl
  have hLa := invariantSubalgebraPair_adjoint (R).parabolicPair (c) hB₁ hci hca
  have hLc := GKCoordinates.subpair_inclusion_conjugateTangent (c).incl Subtype.val_injective hLi hLa hPpc
  let H := L.inclusion.range
  let J₀ := L.tangentImagePair hB₁ hLc
  let Kfine := (R).ambientPair.tangentImagePair hB₁ hQc
  have hp₁ := RationalCoinduction.lieCoinduction_preservesEpimorphisms p
    (R).ambientPair (R).parabolicPair (R).ambient_bracket (R).parabolic_adjoint (R).parabolic_inclusion hQd
    (R).ambientPair.inclusion.range Kfine ((R).ambientPair.tangentImagePair_adjoint hB₁ hQc)
    ((R).ambientPair.tangentImagePair_inclusion hB₁ hQc)
    (R).ambientPair.inclusion.surjective_rangeRestrict hB₁ l₁ hl₁ h₁
  have hr₁ := CompactHecke.isLinearlyReductive_of_normalizedIntegral hB₁ l₁ hl₁ h₁
  have hr₂ := CompactHecke.isLinearlyReductive_of_normalizedIntegral hB₂ l₂ hl₂ h₂
  letI : L.Presentation :=
    (inferInstance : (R).parabolicPair.Presentation).subalgebra L hLi hLa
  letI : M.Presentation :=
    (inferInstance : (R).ambientPair.Presentation).subalgebra M hMi hMa
  have hd := N.finrank_compactRelativeParabolic_tangentQuotient hA L hLi
  exact RationalCoinduction.zuckermanDerived_coinduced_isZero_above_compactParabolicDimension p k
    (R).parabolicPair K M r s rfl hB₁ Q₂.levi_preservesBracket (R).ambient_bracket hK hM hPp
    (R).parabolic_adjoint (R).parabolic_inclusion hKa hKi hMa hMi Q₂.levi_adjoint_differential hQd
    (G).inclusion.surjective_rangeRestrict hr₂ hr₁ hp₁ L hLi hLa H J₀
    (L.tangentImagePair_inclusion hB₁ hLc) (L.tangentImagePair_adjoint hB₁ hLc)
    L.inclusion.surjective_rangeRestrict n (hd.symm ▸ hn) ((R).normalizedInflationFunctor.obj Z)

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData

namespace ClassicalFPP.BottomLayerCartan

open SectionFour

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)
  (a : C.Weight) (ha : C.Dominant (fun _ ↦ True) a) (h : C.ContainsLambdaAParabolic a)

local notation "hne" => C.ne_zero_of_containsLambdaAParabolic a h
local notation "hc" => C.projectedParameterCompactStabilizer_connected a
local notation "hp" => C.projectedParameterCompactStabilizer_pointsSeparate_of_connected a hc
local notation "Q₁" => C.projectedParameterParabolic a ha hne
local notation "N" => C.projectedNestedParabolic a ha hne h hp hc
local notation "R" => (N).relative

local notation "C₁" => C.projectedParameterCompactStabilizer a

set_option maxHeartbeats 180000 in
private def stagesOfDecompositions
    (l₁ : WithConv (C₁ →ₗ[ℂ] ℂ)) (hl₁ : CompactHecke.IsLeftIntegral l₁) (h₁ : l₁ 1 = 1)
    (l₂ : WithConv (B →ₗ[ℂ] ℂ)) (hl₂ : CompactHecke.IsLeftIntegral l₂) (h₂ : l₂ 1 = 1)
    (D₀ : FiniteCoalgebraDecomposition (ℂ ⊗[ℝ] A₀)) (D₂ : FiniteCoalgebraDecomposition B)
    (Z : Representations.{u} (Q₁).leviPair) (hZ : Z.IsHarishChandra)
    (lam : Module.Dual ℂ (Q₁).C.h) (hχ : (Q₁).HasLeviInfinitesimalCharacter Z lam) :
    (Q₁).rightCohomologicalInduction (Q₁).degree Z ≅
      Q.rightCohomologicalInduction Q.degree
        (((R).rightInductionFunctor Q.levi_preservesBracket (R).degree).obj Z) := by
  letI := D₀.decidable
  letI := D₂.decidable
  have hv := (N).relativeRightInduction_isZero_above_degree C.ambientPoints hp C.leviPoints
    l₁ hl₁ h₁ l₂ hl₂ h₂ Z
  exact C.projectedRightInductionStagesIsoObj_of_relativeVanishing
    (ι := D₀.Index) (κ := D₂.Index) a ha h l₁ hl₁ h₁ l₂ hl₂ h₂
    D₀.summand D₀.internal D₀.finite D₂.summand D₂.internal D₂.finite
    D₀.trivial D₀.trivial_eq D₂.trivial D₂.trivial_eq Z hZ lam hχ hv

set_option maxHeartbeats 180000 in
/-- The original projected parabolic and the successive normalized right
inductions give isomorphic modules in the middle degree. -/
def projectedRightInductionStagesIsoObj
    (Z : Representations.{u} (Q₁).leviPair) (hZ : Z.IsHarishChandra)
    (lam : Module.Dual ℂ (Q₁).C.h) (hχ : (Q₁).HasLeviInfinitesimalCharacter Z lam) :
    (Q₁).rightCohomologicalInduction (Q₁).degree Z ≅
      Q.rightCohomologicalInduction Q.degree
        (((R).rightInductionFunctor Q.levi_preservesBracket (R).degree).obj Z) := by
  let C' := C.projectedParameterBottomLayerCartan a ha hne hp hc
  let I₁ := CompactHecke.normalizedLeftIntegral hp C'.levi_isLinearlyReductive
  let I₂ := CompactHecke.normalizedLeftIntegral C.leviPoints C.levi_isLinearlyReductive
  exact C.stagesOfDecompositions a ha h
    I₁.val I₁.property.1 I₁.property.2 I₂.val I₂.property.1 I₂.property.2
    (Classical.choice (nonempty_finiteCoalgebraDecomposition C.ambientPoints C.ambient_isLinearlyReductive))
    (Classical.choice (nonempty_finiteCoalgebraDecomposition C.leviPoints C.levi_isLinearlyReductive)) Z hZ lam hχ

end ClassicalFPP.BottomLayerCartan
