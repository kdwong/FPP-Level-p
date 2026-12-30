import AlgebraicFPP.UnitaryBlockSubquotient
import AlgebraicFPP.UnitaryCoverQuotient

/-! Transfer of the angular subquotient to the normalized parabolic coefficient. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D E h : Type}
  [CommRing B] [HopfAlgebra ℝ B] [CommRing D] [HopfAlgebra ℂ D]
  [CommRing E] [HopfAlgebra ℝ E] [LieRing h] [LieAlgebra ℂ h]
  (Q : C.BlockInductionCoordinates d (ℂ ⊗[ℝ] B) D)
  (S : GKCoordinates (ℂ ⊗[ℝ] E) h) [W : S.Presentation]

local notation "J" => ℂ ⊗[ℝ] (B ⊗[ℝ] E)
local notation "K" => ℂ ⊗[ℝ] (A ⊗[ℝ] E)
variable {A₁ l : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing l] [LieAlgebra ℂ l]
  {M : GKCoordinates (ℂ ⊗[ℝ] A₁) l} [M.Presentation]
  (hc : ∀ z : ℂ ⊗[ℝ] (B ⊗[ℝ] E), z*z = z → z = 0 ∨ z = 1)
  (hk : ∀ z : ℂ ⊗[ℝ] (A₁ ⊗[ℝ] E), z*z = z → z = 0 ∨ z = 1)

local notation "K₁" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] E)
variable {A₀ B₁ B₂ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P₀ : CartanPair A₀ g₀} [P₀.pairCoordinates.Presentation]
  {Q₁ : ProperThetaStableParabolic P₀ B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P₀ B₂} [Q₂.ambientPair.Presentation]
  (N : NestedNormalizedParabolicData Q₁ Q₂)
  {γ : PairConjugation M} (π : SectionSeven.PairCover F.conjugation γ)
  (b₀ : AlgebraicCover (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] E)) Q₂.leviPair (productPairCoordinates M S))

local notation "c₀" => π.algebraic.exterior S hk
variable (hJ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] E)))
variable {D₀ : Type} [CommRing D₀] [HopfAlgebra ℂ D₀]
  {L : InductionStage (A := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] E)) (productPairCoordinates M S) D₀}
  (b : StageCover N.relative.stage L) (c : StageCover (Q.stage.exterior S hc) L)
open RationalCoinduction SectionTen
local notation "p₂" => (⊤ : LieSubalgebra ℂ h)
local notation "j" => productParabolicEquiv Q.parabolic (p₂)

private theorem relative_element
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] E)))]
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ D₀)]
    (hb : b.F = b₀) (he : c.F = (c₀))
    (hl : ∀ z : l × h, (b₀.lie z).val ∈ Q₁.l ↔ π.lie z.1 ∈ Q.levi)
    (hr : Q.RadicalMatch S hc b c) (x : Q.levi) (y : p₂) :
    ((Q.relativeProduct S hc b c hr).levi x y).val =
      (b₀.lie (π.lie.symm x.val,y.val)).val := by
  let r := Q.relativeProduct S hc b c hr
  let z := r.parabolic (LieSubalgebra.inclusion Q.levi_le x,y)
  have hz : z.val = b₀.lie (π.lie.symm x.val,y.val) := by
    have e := Q.included_parabolic S hc b c (LieSubalgebra.inclusion Q.levi_le x) y
    rw [hb,he,AlgebraicCover.exterior_symm] at e
    exact e
  have hw : z.val.val ∈ Q₁.l := by
    rw [hz,hl]
    change π.lie (π.lie.symm x.val) ∈ Q.levi
    rw [π.lie.apply_symm_apply]
    exact x.property
  let w : Q₁.l := ⟨z.val.val,hw⟩
  have hj : r.levi x y = w := by
    have h : z = N.relativeLeviInParabolic w := Subtype.ext (Subtype.ext rfl)
    exact (congrArg N.relative.projection h).trans
      ((N.projection_eq (N.relativeLeviInParabolic w)).trans (Q₁.projection_levis w))
  rw [hj]
  exact congrArg Subtype.val hz

/-- On the common cover the traces of the two nilpotent radicals
agree. The opposite twist cancels the character on the first
summand of the Levi. -/
theorem cover_of_block_subquotient
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] E)))]
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ D₀)]
    (hb : b.F = b₀) (he : c.F = (c₀))
    (hl : ∀ z : l × h, (b₀.lie z).val ∈ Q₁.l ↔ π.lie z.1 ∈ Q.levi)
    (hr : Q.RadicalMatch S hc b c) (h₁ : ∀ z : D₀, z*z = z → z = 0 ∨ z = 1)
    (hB : ∀ z : ℂ ⊗[ℝ] B, z*z = z → z = 0 ∨ z = 1)
    (η : PairCharacter M) (U : Representations.{0} Q₁.leviPair)
    (hU : Q.BlockSubquotient S π.lie η.differential (fun x y ↦ (b₀.lie (x,y)).val) U) :
    ∃ (Z : Representations.{0} Q.leviPair) (Y : Representations.{0} S),
      Q.IsPrincipalSeries Z ∧ HasFiniteMultiplicities Y.coaction ∧
      Representations.IsSubquotient (b.H.pull (N.relative.normalizedInflationFunctor.obj U))
        (Q.coverCoefficient S hc c hJ hB (inversePairCharacter (η.onFirst S)) Z Y) := by
  obtain ⟨Z,Y,hZ,hY,h⟩ := hU
  refine ⟨Z,Y,hZ,hY,IsActionSubquotient.to_pair h₁ ?_⟩
  let χ := inversePairCharacter (η.onFirst S)
  let r := Q.relativeProduct S hc b c hr
  apply h
  intro w
  obtain ⟨⟨x,y⟩,e⟩ := (j).surjective (c.H.lie w)
  have hw : w = c.H.lie.symm ((j) (x,y)) :=
    (c.H.lie.symm_apply_apply _).symm.trans (congrArg c.H.lie.symm e.symm)
  have hp : b.H.lie w = r.parabolic (x,y) := congrArg b.H.lie hw
  let u := π.lie.symm (Q.projection x).val
  have hu : π.lie u ∈ Q.levi :=
    (π.lie.apply_symm_apply (Q.projection x).val).symm ▸ (Q.projection x).property
  have hu' : (⟨π.lie u,hu⟩ : Q.levi) = Q.projection x :=
    Subtype.ext (π.lie.apply_symm_apply _)
  refine ⟨u,hu,y.val,r.levi (Q.projection x) y,
    LinearMap.trace ℂ Q.radical (Q.radicalAction x),
    Q.relative_element S hc hk N π b₀ b c hb he hl hr (Q.projection x) y,?_,?_⟩
  · intro v t
    change (Q.coverCoefficient S hc c hJ hB χ Z Y).action w (v ⊗ₜ[ℂ] t) = _
    rw [hw,Q.cover_coefficient_action S hc c hJ hB χ Z Y x y,hu',he,
      AlgebraicCover.exterior_symm]
    dsimp only [χ]
    rw [PairCharacter.inverse_onFirst_apply,neg_neg,add_right_comm]
    rfl
  · intro v
    change (N.relative.normalizedInflationFunctor.obj U).action (b.H.lie w) v = _
    rw [N.relative.normalized_action_trace,hp,r.projection,r.radical_trace]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
