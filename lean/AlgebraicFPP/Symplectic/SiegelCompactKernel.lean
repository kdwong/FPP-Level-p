import AlgebraicFPP.Symplectic.SiegelBlockIdeal
import AlgebraicFPP.Symplectic.SignedBlockQuotient
import ClassicalFPP.SectionFiveQuaternionicContentCentralizerBlocks
import ClassicalFPP.SectionFiveQuaternionicSiegelCompactHopf

/-! Matching the actual compact subgroup of the fine quaternionic Levi. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 960000
set_option maxRecDepth 3900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.SiegelBlocks
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ}
private local instance fineCompactOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "Idx" => Fin p ⊕ Fin q
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "S" => ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q
local notation "M" => compactFactorUniversalBlocks p q 1
local notation "Coord" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "ev" => quaternionicSiegelCompactProductEval p q

variable {α : Weight p} {β : Weight q} {d : UnitaryBlockDatum p q} {t : ℤ}
  (hd : d.IsValid) (hw : d.lowestWeight = translateUnitaryWeight (quaternionicUnitaryWeight α β) t)

local notation "L" => quaternionicContentCoordinates α β
local notation "b" => Sum.elim d.topBlock d.bottomBlock

variable {F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q}
  {C : UnitaryMatrixCoordinates F} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (U : C.BlockInductionCoordinates d B D)


local notation "cf" => (quaternionicContentCompactLeviRestriction α β).hom
local notation "cs" => (quaternionicSiegelCompactLeviRestriction p q).hom
local notation "a" => quaternionicSiegelCompactHopfEquiv p q

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicCompactProductMatrix

private local instance : CommRing (quaternionicSiegelCompactLeviCoordinateAlgebra p q) :=
  inferInstance
private local instance : HopfAlgebra ℂ (quaternionicSiegelCompactLeviCoordinateAlgebra p q) :=
  inferInstance

private theorem siegel_evaluate (x : Coord) : (a) ((cs) x) = (ev) x :=
  DFunLike.congr_fun (quaternionicSiegelCompactReverse_comp_restriction p q) x

include hd hw in
theorem compact_kernel
    (hC : C.compact = compactUnitaryFactorCoordinates p q)
    (k : quaternionicSiegelCompactLeviCoordinateAlgebra p q →ₐ[ℂ]
      quaternionicContentCompactLeviCoordinateAlgebra α β)
    (hk : ∀ x, k ((cs) x) = (cf) x) (x : Coord) :
    (cf) x = 0 ↔ U.restriction ((a) ((cs) x)) = 0 := by
  have hg : RingHom.ker (cf).toAlgHom.toRingHom =
      (quaternionicContentCentralizerHopfIdeal α β).toIdeal :=
    CommHopfAlgCat.mkQuotient_ker (CommHopfAlgCat.of ℂ (Coord))
      (quaternionicContentCentralizerHopfIdeal α β)
  rw [siegel_evaluate]
  refine signed_block_quotient (quaternionicCompactProductMatrix p q) (M)
    (fun i ↦ ((L) i : ℂ)) (ev) (cf).toAlgHom U.restriction.toAlgHom
    (quaternionicSiegelCompactProductEval_matrix p q)
    (hg.trans (quaternionicContentCentralizerHopfIdeal_eq_span α β)) (compact_ideal hd hw U hC)
    (k.comp (a).symm.toBialgHom.toAlgHom) ?_ x
  intro z
  change k ((a).symm ((ev) z)) = (cf) z
  rw [← siegel_evaluate,BialgEquiv.symm_apply_apply]
  exact hk z

end ClassicalFPP.SectionFive.SiegelBlocks
