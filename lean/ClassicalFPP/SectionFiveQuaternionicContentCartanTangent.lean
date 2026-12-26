import ClassicalFPP.SectionFiveQuaternionicContentParabolicStructure
import ClassicalFPP.SectionFiveQuaternionicCompactCartanComparison
import ClassicalFPP.SectionFiveQuaternionicPointSeparation
import ClassicalFPP.CompactLeviTangentDimension

/-! The compact quaternionic Cartan inside the tangent Lie algebra of its content centralizer. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "t" => originalQuaternionicCompactCartan p q
local notation "hK" => quaternionicCompactProductAlgebraicPointsSeparate p q

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "Q" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "B" => quaternionicContentCompactLeviCoordinateAlgebra α β

private local instance : CommRing B := inferInstance
private local instance : HopfAlgebra ℂ B := inferInstance

theorem quaternionicContentCartan_mem_compactLeviTangent (T : t) :
    T.val ∈ ((Q).compactLeviTangent hK).toSubmodule := by
  rw [(Q).compactLeviTangent_toSubmodule hK]
  change ((T.val : (P).k) : G) ∈ (quaternionicContentLevi α β).toSubmodule
  exact quaternionicFullCartan_le_contentLevi α β
    (originalQuaternionicCartanEquiv p q T).property

theorem exists_quaternionicContentCartan_tangent (T : t) :
    ∃ D : AlgebraicGroupLieAlgebra ℂ B,
      ((Q).leviPair.inclusion D : G) = ((T.val : (P).k) : G) := by
  have hT := quaternionicContentCartan_mem_compactLeviTangent α β hα hβ i₀ T
  obtain ⟨D, hD⟩ := hT
  refine ⟨D, ?_⟩
  have hcompact := DFunLike.congr_fun ((Q).compactLieAtLeviGroup_inclusion hK) D
  have hlevi := DFunLike.congr_fun (Q).levi_inclusion D
  exact hlevi.trans (hcompact.symm.trans (congrArg Subtype.val hD))

private def quaternionicContentCartanBasis (p q : ℕ) :
    Module.Basis (Module.Free.ChooseBasisIndex ℂ (originalQuaternionicCompactCartan p q)) ℂ
      (originalQuaternionicCompactCartan p q) :=
  Module.Free.chooseBasis ℂ (originalQuaternionicCompactCartan p q)

/-- Each element of the original compact Cartan lifts linearly to the
actual tangent Lie algebra of the quaternionic compact content centralizer. -/
def quaternionicContentCartanTangent : t →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ B :=
  let b := quaternionicContentCartanBasis p q
  b.constr ℂ (fun k ↦ Classical.choose
    (exists_quaternionicContentCartan_tangent α β hα hβ i₀ (b k)))

theorem quaternionicContentCartanTangent_eq (T : t) :
    ((Q).leviPair.inclusion
      (quaternionicContentCartanTangent α β hα hβ i₀ T) : G) =
        ((T.val : (P).k) : G) := by
  let b := quaternionicContentCartanBasis p q
  let j : AlgebraicGroupLieAlgebra ℂ B →ₗ[ℂ] G :=
    (Q).l.incl.toLinearMap.comp (Q).leviPair.inclusion.toLinearMap
  let ι : t →ₗ[ℂ] G := (P).k.incl.toLinearMap.comp (t).incl.toLinearMap
  have he : j.comp (quaternionicContentCartanTangent α β hα hβ i₀) = ι := by
    apply b.ext
    intro k
    change j (quaternionicContentCartanTangent α β hα hβ i₀ (b k)) = ι (b k)
    have hb : quaternionicContentCartanTangent α β hα hβ i₀ (b k) =
        Classical.choose (exists_quaternionicContentCartan_tangent α β hα hβ i₀ (b k)) :=
      b.constr_basis ℂ (fun k ↦ Classical.choose
        (exists_quaternionicContentCartan_tangent α β hα hβ i₀ (b k))) k
    exact (congrArg (fun D : AlgebraicGroupLieAlgebra ℂ B ↦
      ((Q).leviPair.inclusion D : G)) hb).trans
        (Classical.choose_spec
          (exists_quaternionicContentCartan_tangent α β hα hβ i₀ (b k)))
  exact LinearMap.congr_fun he T

end ClassicalFPP.SectionFive
