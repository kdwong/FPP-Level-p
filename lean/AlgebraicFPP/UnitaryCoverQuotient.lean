import AlgebraicFPP.UnitaryCoverKernel
import AlgebraicFPP.CoverLieEquivalence
import AlgebraicFPP.RelativeNormalizedAction

/-! A fine Levi quotient induces the normalized parabolic quotient on the covering. -/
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
variable {A₀ D₀ B₀ Q₀ l m : Type}
  [CommRing A₀] [HopfAlgebra ℂ A₀] [CommRing D₀] [HopfAlgebra ℂ D₀]
  [CommRing B₀] [HopfAlgebra ℂ B₀] [CommRing Q₀] [HopfAlgebra ℂ Q₀]
  [LieRing l] [LieAlgebra ℂ l] [LieRing m] [LieAlgebra ℂ m]
  {T : GKCoordinates A₀ l} [H : T.Presentation] {M : GKCoordinates B₀ m} [M.Presentation]
  {l₀ : Type} [LieRing l₀] [LieAlgebra ℂ l₀]
  {T₀ : GKCoordinates D₀ l₀} [T₀.Presentation] {N : RelativeNormalizedInductionData T T₀}
  {L : InductionStage M Q₀}
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B₀)]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ Q₀)]

open RationalCoinduction SectionTen
variable (hc : ∀ z : ℂ ⊗[ℝ] (B ⊗[ℝ] E), z*z = z → z = 0 ∨ z = 1)
  (b : StageCover N.stage L) (c : StageCover (Q.stage.exterior S hc) L)

local notation "p₂" => (⊤ : LieSubalgebra ℂ h)
local notation "j" => productParabolicEquiv Q.parabolic (p₂)
variable (hJ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] E)))
  (hB : ∀ z : ℂ ⊗[ℝ] B, z*z = z → z = 0 ∨ z = 1)
  (χ : PairCharacter M)
  (Z : Representations.{0} Q.leviPair) (Y : Representations.{0} S)

theorem cover_coefficient_quotient
    (h₁ : ∀ z : Q₀, z*z = z → z = 0 ∨ z = 1)
    (hr : Q.RadicalMatch S hc b c) (U : Representations.{0} T₀)
    (hU : Q.MapsOnto S hc b c hJ χ Z Y hr U) :
    ∃ q : Q.coverCoefficient S hc c hJ hB χ Z Y ⟶ b.H.pull (N.normalizedInflationFunctor.obj U),
      Function.Surjective (linearMap q) := by
  obtain ⟨f,hs,hf⟩ := hU
  let V := Q.coverCoefficient S hc c hJ hB χ Z Y
  let W' := b.H.pull (N.normalizedInflationFunctor.obj U)
  refine ⟨ofMap f (intertwines_of_lie h₁ V W' f ?_),hs⟩
  intro w v
  let t : Z.V ⊗[ℂ] Y.V := v
  let r := Q.relativeProduct S hc b c hr
  obtain ⟨⟨x,y⟩,e⟩ := (j).surjective (c.H.lie w)
  have he : w = c.H.lie.symm ((j) (x,y)) :=
    (c.H.lie.symm_apply_apply _).symm.trans (congrArg c.H.lie.symm e.symm)
  have hp : b.H.lie w = r.parabolic (x,y) := congrArg b.H.lie he
  change f ((Q.coverCoefficient S hc c hJ hB χ Z Y).action w t) =
    (N.normalizedInflationFunctor.obj U).action (b.H.lie w) (f t)
  rw [N.normalized_action_trace,hp,r.projection,r.radical_trace,he,
    Q.cover_coefficient_action S hc c hJ hB χ Z Y x y,map_add,map_add,map_smul,map_smul,
    hf (Q.projection x) y t,neg_smul,add_right_comm _ _ (-_),add_neg_cancel_right]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
