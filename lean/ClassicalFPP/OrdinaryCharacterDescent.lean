import ClassicalFPP.PairCharacterQuotient
import ClassicalFPP.OrdinaryNormalizedData
import ClassicalFPP.ConjugateCartanGrading

/-! Descent of an inducing exponent to the Levi after removing the modular half-density. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

namespace OrdinaryInduction.NormalizedData
open LieAlgebra SectionFour
variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P L)

local notation "q" => N.parabolicData.parabolic
local notation "π" => N.parabolicData.projection
local notation "Q" => N.parabolicData.parabolicPair

variable (H : N.parabolicData.parabolic)
  (hr : LinearMap.range N.parabolicData.radicalEmbedding = positiveAdjointSpace H.val)

include hr in
theorem character_zero_on_radical (d : (q) →ₗ⁅ℂ⁆ ℂ) (X : q) (hx : π X = 0) :
    d X = 0 := by
  have hm : X.val ∈ positiveAdjointSpace H.val := by
    rw [← hr,N.parabolicData.radical_range]
    exact ⟨X,hx,rfl⟩
  have he : positiveAdjointSpace H.val ≤
      (LinearMap.ker d.toLinearMap).map (q).incl.toLinearMap := by
    refine iSup_le fun z ↦ iSup_le fun hz y hy ↦ ?_
    have hh : y ∈ LinearMap.range N.parabolicData.radicalEmbedding := by
      rw [hr]
      exact Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz hy)
    rw [N.parabolicData.radical_range] at hh
    obtain ⟨Y,_,rfl⟩ := hh
    refine ⟨Y,?_,rfl⟩
    have hY : ⁅H,Y⁆ = z • Y := Subtype.ext (Module.End.mem_eigenspace_iff.mp hy)
    have hd := congrArg d hY
    rw [LieHom.map_lie,Ring.lie_def,mul_comm,sub_self,map_smul,smul_eq_mul] at hd
    have hz' : z ≠ 0 := fun e ↦ by rw [e,Complex.zero_re] at hz; exact lt_irrefl _ hz
    exact (mul_eq_zero.mp hd.symm).resolve_left hz'
  obtain ⟨Y,hy,hxy⟩ := he hm
  rw [← show Y = X from Subtype.ext hxy]
  exact hy

include hr in
/-- The parabolic character is the inflation of the Levi character
times the normalizing half-density. -/
theorem exists_levi_character (hs : Function.Surjective N.parabolicData.projection)
    (α : PairCharacter (Q)) :
    ∃ γ : PairCharacter L, γ.value = α.value ∧ ∀ X : q,
      γ.differential (π X) + N.halfDensity.differential X = α.differential X :=
  PairCharacter.exists_quotient (π) hs N.parabolicData.projection_inclusion
    N.parabolicData.projection_adjoint α N.halfDensity N.compact_trivial
    (fun X hx ↦ (N.character_zero_on_radical H hr α.differential X hx).trans
      (N.character_zero_on_radical H hr N.halfDensity.differential X hx).symm)

end OrdinaryInduction.NormalizedData
end ClassicalFPP
