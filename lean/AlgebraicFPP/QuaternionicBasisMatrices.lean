import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveQuaternionicWeightCoordinates
import ClassicalFPP.SectionFiveQuaternionicCompactWeightData
import ClassicalFPP.SectionFiveQuaternionicCompactCartanComparison
import ClassicalFPP.SectionFiveMinusculeCoroots

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

open LieAlgebra
open scoped ComplexConjugate

namespace CompactWeightData

open SectionFour SectionFive SectionSix
set_option maxHeartbeats 680000

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "Idx" => Fin p ⊕ Fin q
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "b" => originalQuaternionicCompactCartanBasis p q

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε

private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

theorem quaternionic_basis_matrix (i : Fin p ⊕ Fin q) :
    (E) ((b) i).val.val = symplecticLevi (Matrix.diagonal (Pi.single i 1)) := by
  let t := originalQuaternionicCartanEquiv p q ((b) i)
  have ht : quaternionicFullCartanEquiv ε hε t = minusculeDiagonal (Pi.single i 1) := by
    apply (minusculeCartanEquiv (I := Idx)).injective
    dsimp only [t]
    rw [originalQuaternionicCartanEquiv_coordinates,
      originalQuaternionicCompactCartanBasis_coordinates]
    ext j
    change _ = minusculeCartanCoordinate j (minusculeDiagonal (Pi.single i 1))
    rw [minusculeCartanCoordinate_diagonal]
    cases i <;> cases j <;> simp [Pi.single_apply]
  exact congrArg Subtype.val ht

theorem quaternionic_basis_conjugate (i : Fin p ⊕ Fin q) :
    complexificationConjugation (quaternionicSymplecticRealLie ε) ((b) i).val.val =
      -((b) i).val.val := by
  obtain ⟨Y,hY⟩ := originalQuaternionicCompactCartanBasis_imaginary_compact p q i
  rw [hY,complexificationConjugation_tmul,Complex.conj_I,TensorProduct.neg_tmul]

end CompactWeightData
end ClassicalFPP
