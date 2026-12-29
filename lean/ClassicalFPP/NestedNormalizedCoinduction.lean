import SharedGK.Modules.Basic
import SharedGK.Modules.Subpairs
import ClassicalFPP.NormalizedParabolicCoaction
import ClassicalFPP.RelativeInflationActions
import ClassicalFPP.NestedParabolicFinePairs
import ClassicalFPP.ParabolicCoinductionSplitLie
import ClassicalFPP.NormalizedParabolicCoinvariantAdjunction
import ClassicalFPP.SectionFourRestrictedPairCharacter

noncomputable section

set_option quotPrecheck false

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData

universe u

private theorem coinduction_square {B g h : Type u}
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates B g} [P.Presentation] {R' : GKCoordinates B h} [R'.Presentation] {j : h →ₗ⁅ℂ⁆ g}
    {X X' Y Y' : Representations.{u} P} {V V' : Representations.{u} R'}
    {a : X.V →ₗ[ℂ] V.V} {b : X'.V →ₗ[ℂ] V'.V}
    {e₀ : Y.V →ₗ[ℂ] V.V} {e₁ : Y'.V →ₗ[ℂ] V'.V}
    (h₁ : IsCoinductionCounit j Y' V' e₁) (p : X ⟶ X') (q : Y ⟶ Y')
    (i₀ : X ⟶ Y) (i₁ : X' ⟶ Y') (f : V.V →ₗ[ℂ] V'.V)
    (hi₀ : e₀.comp (linearMap i₀) = a) (hi₁ : e₁.comp (linearMap i₁) = b)
    (hp : b.comp (linearMap p) = f.comp a) (hq : e₁.comp (linearMap q) = f.comp e₀) :
    p ≫ i₁ = i₀ ≫ q := by
  have h := h₁.2 X (e₁.comp (linearMap (p ≫ i₁)))
    (pairRestriction_comp_source j LinearMap.id h₁.1 (morphism_intertwines (p ≫ i₁)))
  refine hom_ext (h.unique ⟨morphism_intertwines (p ≫ i₁), rfl⟩
    ⟨morphism_intertwines (i₀ ≫ q), ?_⟩)
  rw [linearMap_comp, linearMap_comp, ← LinearMap.comp_assoc, hq, LinearMap.comp_assoc,
    hi₀, ← LinearMap.comp_assoc, hi₁, hp]

variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation] (N : NestedNormalizedParabolicData Q₁ Q₂)

local notation "R" => N.relative
local notation "φ" => (R).compact.coordinate
local notation "F" => N.fineOuterParabolicPair
local notation "i" => LieSubalgebra.inclusion N.parabolic_le
local notation "s" => LieSubalgebra.inclusion Q₂.levi_le_parabolic
local notation "p" => Q₂.projection

/-- The outer parabolic is stable under the compact group of the finer Levi. -/
instance fineOuterPresentation : (N.fineOuterParabolicPair).Presentation :=
  (inferInstance : Q₁.ambientPair.Presentation).subalgebra N.fineOuterParabolicPair
    N.fineOuterParabolic_inclusion N.fineOuterParabolic_adjoint

/-- The outer normalization character inflated to its parabolic. -/
def outerParabolicCharacter (_ : NestedNormalizedParabolicData Q₁ Q₂) : PairCharacter Q₂.parabolicPair :=
  restrictPairCharacterLie Q₂.radicalPairCharacter p ⟨Q₂.parabolic_projection_inclusion, Q₂.projection_rational⟩

/-- The same outer character with the fine compact group. -/
def fineOuterParabolicCharacter : PairCharacter F :=
  restrictPairCharacterCompact N.outerParabolicCharacter φ
    ⟨⟨coordinateTangentMap φ, coordinateTangentMap_functional φ, rfl⟩, rfl⟩

private def fineOuterCharacterOnFineParabolic : PairCharacter Q₁.parabolicPair :=
  restrictPairCharacterLie N.fineOuterParabolicCharacter i ⟨N.fineParabolic_inclusion, N.fineParabolic_adjoint⟩

local notation "χ" => N.fineOuterParabolicCharacter
local notation "ψ" => N.fineOuterCharacterOnFineParabolic
local notation:max "U" Z:arg => (R).normalizedInflationFunctor.obj Z
local notation:max "V" Z:arg => (R).normalizedCoinductionFunctor.obj Z
set_option hygiene false in
local notation:max "ε" Z:arg => RationalCoinduction.evaluation.{u, u, u} (R).parabolic (U Z) (R).ambient_bracket

/-- After relative normalized coinduction, the intermediate parabolic
coefficient is inflated and twisted by the outer determinant. -/
def fineNormalizedIntermediate (Z : Representations.{u} Q₁.leviPair) : Representations.{u} F :=
  pairCharacterTwist χ (inflate p N.outerProjection_inclusion N.outerProjection_adjoint (V Z))

/-- Successive normalized rational Lie coinduction before applying the
compact-finite functors. -/
abbrev fineStagedCoinduced (Z : Representations.{u} Q₁.leviPair) : Representations.{u} Q₁.ambientPair :=
  RationalCoinduction.coinduced.{u, u, u} Q₂.q (N.fineNormalizedIntermediate Z) Q₁.ambient_preservesBracket

/-- The normalized intermediate coefficients and their original pair maps. -/
def fineNormalizedIntermediateFunctor : Representations.{u} Q₁.leviPair ⥤ Representations.{u} F :=
  (R).normalizedCoinductionFunctor ⋙
    restrictLieFunctor p N.outerProjection_inclusion N.outerProjection_adjoint ⋙
    characterTwistFunctor χ

/-- The two normalized coinductions with the fine compact group fixed. -/
def fineStagedCoinductionFunctor : Representations.{u} Q₁.leviPair ⥤ Representations.{u} Q₁.ambientPair :=
  N.fineNormalizedIntermediateFunctor ⋙ RationalCoinduction.lieCoinductionFunctor Q₂.q
    Q₁.ambientPair F Q₁.ambient_preservesBracket N.fineOuterParabolic_adjoint N.fineOuterParabolic_inclusion

variable (hu : Q₂.u ≤ Q₁.u)
  (hsum : Q₁.u.toSubmodule = Q₂.u.toSubmodule ⊔ (Q₁.u.toSubmodule ⊓ Q₂.l.toSubmodule))
  (hp : AlgebraicPointsSeparate B₁)

local notation "p₀" => N.fineParabolicProjection hu
local notation:max "Z₂" Z:arg => N.fineNormalizedIntermediate Z
local notation:max "Z₁" Z:arg => pairCharacterTwist ψ
  (inflate p₀ (N.fineProjection_inclusion hu) (N.fineProjection_adjoint hu hp) (U Z))
set_option hygiene false in
local notation:max "a" Z:arg => RationalCoinduction.evaluation.{u, u, u} Q₂.q (Z₂ Z) Q₁.ambient_preservesBracket
local notation:max "e" Z:arg => (ε Z).comp (a Z)

set_option maxHeartbeats 650000 in
/-- The fine normalized coefficient agrees with the two successive
normalizations by the identity on the original inducing space. -/
def fineNormalizedCoefficientIso (Z : Representations.{u} Q₁.leviPair) :
    Q₁.normalizedParabolic Z ≅ Z₁ Z := by
  refine isoOfLinearEquiv (LinearEquiv.refl ℂ Z.V) ⟨?_, ?_⟩
  · intro x z₀
    let z : Z.V := z₀
    change Q₁.leviDeterminantTwist Z.action (Q₁.projection x) z =
      (pairCharacterTwist ψ (inflate p₀ (N.fineProjection_inclusion hu)
        (N.fineProjection_adjoint hu hp) (U Z))).action x z
    erw [Q₁.leviDeterminantTwist_apply, pairCharacterTwist_action]
    have hz : (show Z.V from (U Z).action (p₀ x) z) =
        Z.action ((R).projection (p₀ x)) z + (R).determinant.differential (p₀ x) • z :=
      pairCharacterTwist_action (R).determinant
        ((restrictLieFunctor (R).projection (R).projection_inclusion (R).projection_adjoint).obj Z)
        (p₀ x) z
    change Z.action (Q₁.projection x) z + Q₁.determinantTrace (Q₁.projection x) • z =
      (show Z.V from (U Z).action (p₀ x) z) + Q₂.determinantTrace (p (i x)) • z
    rw [hz, N.determinantTrace_fineParabolic hu hsum x, add_smul, N.projection_fineProjection hu]
    abel
  · apply LinearMap.ext
    intro z
    change (Z₁ Z).coact z =
      TensorProduct.map (LinearMap.id : Z.V →ₗ[ℂ] Z.V) (LinearMap.id : B₁ →ₗ[ℂ] B₁)
        ((Q₁.normalizedParabolic Z).coact z)
    rw [pairCharacterTwist_coact, inflate_coact,
      (R).normalizedInflationFunctor_coact]
    rw [Q₁.normalizedParabolic_coact Z]
    exact shift_twice (N.determinantCharacter_stages hu hsum hp) (Z.coact z)

private theorem fineNormalizedIntermediate_counit (Z : Representations.{u} Q₁.leviPair) :
    IsCoinductionCounit i (Z₂ Z) (Z₁ Z) (ε Z) := by
  have hε : IsCoinductionCounit (R).parabolic.incl (V Z) (U Z) (ε Z) :=
    RationalCoinduction.evaluation_isCounit.{u, u, u} (R).parabolic (U Z) (R).ambient_bracket
  have hI := isCoinduced_inflate_of_split hp p N.outerProjection_inclusion N.outerProjection_adjoint
    s N.outerSection_inclusion N.outerSection_adjoint Q₂.projection_levis i (R).parabolic.incl
    p₀ (N.fineProjection_inclusion hu) (N.fineProjection_adjoint hu hp) N.relativeParabolicSection
    (N.fineProjection_section hu) (fun _ ↦ rfl) (fun _ ↦ rfl) (N.fineProjection_kernel_lift hu)
    (ε Z) hε.1 hε.2
  exact IsCoinductionCounit.twist hI χ ψ
    (restrictPairCharacterLie_compatible χ i ⟨N.fineParabolic_inclusion, N.fineParabolic_adjoint⟩)

private theorem fineStagedCoinduced_counit (Z : Representations.{u} Q₁.leviPair) :
    IsCoinductionCounit Q₁.q.incl (N.fineStagedCoinduced Z) (Z₁ Z) (e Z) := by
  have ha : IsCoinductionCounit Q₂.q.incl (N.fineStagedCoinduced Z) (Z₂ Z) (a Z) :=
    RationalCoinduction.evaluation_isCounit.{u, u, u} Q₂.q (Z₂ Z) Q₁.ambient_preservesBracket
  exact IsCoinductionCounit.comp Q₂.q.incl i N.fineOuterParabolic_inclusion
    N.fineOuterParabolic_adjoint ha (N.fineNormalizedIntermediate_counit hu hp Z)

include hu hsum hp in
/-- The normalized fine coinduced module agrees with the two successive
coinductions at the fine compact group. The comparison carries the
normalized fine counit to the composite counit on the inducing space. -/
theorem exists_normalizedCoinductionStagesIso (Z : Representations.{u} Q₁.leviPair) :
    ∃ E : Q₁.normalizedCoinduced.{u, u, u} Z ≅ N.fineStagedCoinduced Z,
      (e Z).comp (linearMap E.hom) = Q₁.normalizedCoinductionCounit Z := by
  have hstage := N.fineStagedCoinduced_counit hu hp Z
  have he : IsCoinductionCounit Q₁.q.incl (Q₁.normalizedCoinduced.{u, u, u} Z)
      (Q₁.normalizedParabolic Z) (Q₁.normalizedCoinductionCounit Z) :=
    RationalCoinduction.evaluation_isCounit.{u, u, u} Q₁.q (Q₁.normalizedParabolic Z) Q₁.ambient_preservesBracket
  have hiso := exists_coinduced_iso_with_counit (j := Q₁.q.incl)
    (M := Q₁.normalizedCoinduced.{u, u, u} Z) (M' := N.fineStagedCoinduced Z)
    (Z := Q₁.normalizedParabolic Z) (Z' := Z₁ Z) (Q₁.normalizedCoinductionCounit Z)
    (e Z) he.1 hstage.1 he.2 hstage.2 (N.fineNormalizedCoefficientIso hu hsum hp Z)
  obtain ⟨E, hE⟩ := hiso
  exact ⟨E, hE⟩

private theorem fineStagedCoinductionFunctor_counit {Z W : Representations.{u} Q₁.leviPair} (f : Z ⟶ W) :
    (e W).comp (linearMap (N.fineStagedCoinductionFunctor.map f)) = (linearMap f).comp (e Z) := by
  let g := N.fineNormalizedIntermediateFunctor.map f
  have ha := RationalCoinduction.lieCoinduction_map_counit Q₂.q Q₁.ambientPair F Q₁.ambient_preservesBracket
    N.fineOuterParabolic_adjoint N.fineOuterParabolic_inclusion g
  have he := RationalCoinduction.lieCoinduction_map_counit (R).parabolic (R).ambientPair (R).parabolicPair (R).ambient_bracket
    (R).parabolic_adjoint (R).parabolic_inclusion ((R).normalizedInflationFunctor.map f)
  change (ε W).comp (linearMap ((R).normalizedCoinductionFunctor.map f)) = (linearMap f).comp (ε Z) at he
  change (ε W).comp ((a W).comp (linearMap (N.fineStagedCoinductionFunctor.map f))) = _
  erw [ha, ← LinearMap.comp_assoc]
  change ((ε W).comp (linearMap ((R).normalizedCoinductionFunctor.map f))).comp (a Z) = _
  erw [he, LinearMap.comp_assoc]

set_option maxHeartbeats 650000 in
/-- The fixed-counit comparison is natural in the fine inducing module. -/
def normalizedCoinductionStagesIso : Q₁.normalizedCoinductionFunctor ≅ N.fineStagedCoinductionFunctor := by
  have h := N.exists_normalizedCoinductionStagesIso hu hsum hp
  let E (Z : Representations.{u} Q₁.leviPair) :
      Q₁.normalizedCoinductionFunctor.obj Z ≅ N.fineStagedCoinductionFunctor.obj Z := (h Z).choose
  refine NatIso.ofComponents («F» := Q₁.normalizedCoinductionFunctor)
    (G := N.fineStagedCoinductionFunctor) E ?_
  intro Z W f
  let f₀ : Z.V →ₗ[ℂ] W.V := linearMap f
  exact coinduction_square (j := Q₁.q.incl) («V» := Z₁ Z) (V' := Z₁ W)
    («a» := Q₁.normalizedCoinductionCounit Z) (b := Q₁.normalizedCoinductionCounit W)
    (e₀ := e Z) (e₁ := e W) (N.fineStagedCoinduced_counit hu hp W)
    (Q₁.normalizedCoinductionFunctor.map f) (N.fineStagedCoinductionFunctor.map f)
    (E Z).hom (E W).hom f₀ (h Z).choose_spec (h W).choose_spec
    (Q₁.normalizedCoinductionFunctor_counit f) (N.fineStagedCoinductionFunctor_counit f)

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
