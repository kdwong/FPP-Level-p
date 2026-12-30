import AlgebraicFPP.UnitaryCoverCoefficient
import AlgebraicFPP.UnitaryRelativeRadical

/-! The kernel condition for the normalized coefficient on a common covering. -/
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

theorem cover_coefficient_kernel (hr : Q.RadicalMatch S hc b c) (w : L.parabolic)
    (hw : N.projection (b.H.lie w) = 0) (v : Z.V ⊗[ℂ] Y.V) :
    (Q.coverCoefficient S hc c hJ hB χ Z Y).action w v =
      LinearMap.trace ℂ N.radical.V (N.radical.action (b.H.lie w)) • v := by
  let r := Q.relativeProduct S hc b c hr
  obtain ⟨⟨x,y⟩,e⟩ := (j).surjective (c.H.lie w)
  have he : w = c.H.lie.symm ((j) (x,y)) :=
    (c.H.lie.symm_apply_apply _).symm.trans (congrArg c.H.lie.symm e.symm)
  have hp : b.H.lie w = r.parabolic (x,y) := congrArg b.H.lie he
  rw [hp] at hw
  obtain ⟨hx,hy⟩ := (r.kernel x y).mp hw
  rw [hp,r.radical_trace,he,Q.cover_coefficient_action S hc c hJ hB χ Z Y x y,hx,hy]
  change (show Z.V ⊗[ℂ] Y.V from (productPairTensor Q.leviPair S hJ Z Y).action 0 v) +
    LinearMap.trace ℂ Q.radical (Q.radicalAction x) • v +
    (-χ.differential (c.F.lie.symm 0)) • v = _
  rw [map_zero,map_zero,map_zero,neg_zero,zero_smul,add_zero,LinearMap.zero_apply,zero_add]

/-- The compatibility needed of a Langlands quotient on the fine
Levi is purely infinitesimal. -/
def MapsOnto (hr : Q.RadicalMatch S hc b c) (U : Representations.{0} T₀) : Prop :=
  ∃ f : Z.V ⊗[ℂ] Y.V →ₗ[ℂ] U.V, Function.Surjective f ∧
    ∀ (x : Q.levi) (y : p₂) v,
      f ((productPairTensor Q.leviPair S hJ Z Y).action (x,y.val) v) =
        U.action ((Q.relativeProduct S hc b c hr).levi x y) (f v) +
          χ.differential (c.F.lie.symm (x.val,y.val)) • f v

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
