import AlgebraicFPP.Symplectic.SiegelMatchedBlocks
import AlgebraicFPP.Symplectic.SiegelMatrixCoordinates
import AlgebraicFPP.Symplectic.NestedBlockAxes
import AlgebraicFPP.Symplectic.QuaternionicLeviMatrices

/-! Matrix entries of the fine Levi viewed inside the Siegel Levi. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxHeartbeats 1550000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "D[" r "," t "]" => originalQuaternionicCompactWeightData r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t
open CategoryTheory

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal


variable {p q : ℕ} (α : Weight p) (β : Weight q)
    (ha : Antitone α) (hb : Antitone β) (i : Fin p ⊕ Fin q)

local notation "Q" => quaternionicSiegelProperParabolic p q α β ha hb i
local notation "R" => quaternionicContentProperParabolic α β ha hb i
local notation "N" => siegelNestedData α β ha hb i

local notation "b₀" => originalQuaternionicCompactCartanBasis p q
local notation "b₁" => (originalQuaternionicCompactCartanBasis p q).map
  (originalQuaternionicCartanEquiv p q).toLinearEquiv
local notation "J" => quaternionicSiegelLeviLieEquiv p q α β ha hb i
local notation "S" => quaternionicSiegelMatrixCoordinates p q

variable (F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q)
    (hγ : F.conjugation = quaternionicSiegelUnitaryConjugation p q α β ha hb i)
local notation "Cu" => siegelMatrixCoordinates p q α β ha hb i F hγ
variable {d : UnitaryBlockDatum p q} {B D : Type}
    [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (U : (siegelMatrixCoordinates p q α β ha hb i F hγ).BlockInductionCoordinates d B D)
    (r : U.RelativeCoordinates (siegelNestedData α β ha hb i).relative (siegel_identifies α β ha hb i))


local notation "D₀" => Contents.realization α β ha hb i

theorem siegel_relative_matrix {t : ℤ} (hd : d.IsValid)
    (hw : d.lowestWeight = translateUnitaryWeight (quaternionicUnitaryWeight α β) t)
    (x : U.levi) :
    (Cu).lie x.val = ((D₀).matrix (r.levi x)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
  let Z := LieSubalgebra.inclusion (N).levi_le (r.levi x)
  have he : (Cu).lie ((J).symm Z) = ((D₀).matrix (r.levi x)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm :=
    quaternionicSiegelLeviLieEquiv_inverse_matrix p q α β ha hb i Z
  have hm : (J).symm Z ∈ U.levi := by
    apply (U.levi_entries _).mpr
    intro a b hab
    rw [he]
    exact (D₀).support (r.levi x) _ _
      (fun h ↦ hab ((SiegelBlocks.fine_eq hd hw _ _).mp h))
  have hx := (N).relative_levi_preimage U (siegel_identifies α β ha hb i) r (r.levi x) hm
  rw [r.levi.symm_apply_apply] at hx
  exact (congrArg (Cu).lie hx).trans he

end ClassicalFPP.SectionFive
