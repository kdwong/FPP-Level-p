import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryNormalizedTensor
import AlgebraicFPP.UnitaryRelativeRadical
import AlgebraicFPP.UnitaryProductKernel
import AlgebraicFPP.UnitaryCharacterProjection

/-! Comparison of normalized Lie actions from the unnormalized Levi actions. -/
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

/-- A translated Lie intertwiner of the two Levi actions also
intertwines the normalized parabolic actions. -/
theorem normalized_intertwines
    (hr : Q.RadicalMatch S hc b c)
    (hJ : AlgebraicPointsSeparate J) (hB : ∀ z : ℂ ⊗[ℝ] B, z*z = z → z = 0 ∨ z = 1)
    (χ : PairCharacter M) (U : Representations.{0} T₀)
    (Z : Representations.{0} Q.leviPair) (Y : Representations.{0} S)
    (f : U.V ≃ₗ[ℂ] Z.V ⊗[ℂ] Y.V)
    (hf : ∀ (x : Q.levi) (y : p₂) v,
      f (U.action ((Q.relativeProduct S hc b c hr).levi x y) v) +
        χ.differential (c.F.lie.symm (x.val,y.val)) • f v =
          (productPairTensor Q.leviPair S hJ Z Y).action (x,y.val) (f v))
    (w : L.parabolic) (v : U.V) :
    f ((N.normalizedInflationFunctor.obj U).action (b.H.lie w) v) +
      χ.differential w.val • f v =
      (Q.stage.exteriorCoefficient S hc hJ (Q.normalized hB Z) Y).action (c.H.lie w) (f v) := by
  let r := Q.relativeProduct S hc b c hr
  obtain ⟨⟨x,y⟩,he⟩ := (j).surjective (c.H.lie w)
  have hw : w = c.H.lie.symm ((j) (x,y)) :=
    (c.H.lie.symm_apply_apply w).symm.trans (congrArg c.H.lie.symm he.symm)
  have hp : b.H.lie w = r.parabolic (x,y) := congrArg b.H.lie hw
  have hl : c.F.lie w.val = (x.val,y.val) :=
    (c.ambient_lie w.val).trans ((c.parabolic_lie w).trans (congrArg Subtype.val he.symm))
  have ht : χ.differential w.val = χ.differential (c.F.lie.symm ((Q.projection x).val,y.val)) := by
    have h : w.val = c.F.lie.symm (x.val,y.val) :=
      (c.F.lie.symm_apply_apply _).symm.trans (congrArg c.F.lie.symm hl)
    exact (congrArg χ.differential h).trans
      (Q.character_projection (χ.differential.comp c.F.lie.symm.toLieHom) x y.val)
  rw [N.normalized_action_trace,hp,r.projection,r.radical_trace,ht,← he,map_add,map_smul,add_right_comm]
  have hAct := Q.normalized_tensor_action S hB hJ hc Z Y x y (f v)
  exact (congrArg (fun z : Z.V ⊗[ℂ] Y.V ↦ z +
    LinearMap.trace ℂ Q.radical (Q.radicalAction x) • f v) (hf (Q.projection x) y v)).trans hAct.symm

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
