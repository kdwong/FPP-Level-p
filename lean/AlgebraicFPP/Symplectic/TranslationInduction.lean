import AlgebraicFPP.Symplectic.TranslatedParabolic
import AlgebraicFPP.Symplectic.CoordinateInduction
import AlgebraicFPP.Symplectic.CoordinateDegree

/-! Changing only the coordinate algebra of a compact Levi in normalized induction. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ProperThetaStableParabolic
open RationalComodule SectionFour SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B C g : Type}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (a : B ≃ₐc[ℂ] C)

local notation "G" => ℂ ⊗[ℝ] g
local notation "K" => ℂ ⊗[ℝ] A


include a in
theorem translated_connected (hc : ∀ x : B, x * x = x → x = 0 ∨ x = 1) :
    ∀ x : C, x * x = x → x = 0 ∨ x = 1 := by
  intro x hx
  have ht : a.symm x * a.symm x = a.symm x := by rw [← map_mul,hx]
  rcases hc _ ht with e | e
  · exact Or.inl (a.symm.injective (e.trans (map_zero _).symm))
  · exact Or.inr (a.symm.injective (e.trans (map_one _).symm))

open Representations
local notation "U" => Q.translated a

/-- Induction in both coordinate algebras has the same ambient action.
For the inducing representation the Lie action is unchanged. -/
theorem translated_induction (Z : Representations.{0} (U).leviPair)
    (hZ : Z.IsHarishChandra) (hi : Z.IsIrreducible) :
    ∃ M : Representations.{0} Q.leviPair, M.IsHarishChandra ∧ M.IsIrreducible ∧
      (∃ b : Z.V ≃ₗ[ℂ] M.V, ∀ x v, b (Z.action x v) = M.action x (b v)) ∧
      let D := (U).rightCohomologicalInduction (U).degree Z
      let F := Q.rightCohomologicalInduction Q.degree M
      ∃ t : D.V →ₗ[ℂ] F.V, Function.Injective t ∧
        ∀ x v, t (D.action x v) = F.action x (t v) := by
  let d := Q.translation a
  have hB := (inferInstance : Q.ambientPair.Presentation).separates
  have hC := (inferInstance : (U).ambientPair.Presentation).separates
  have hK := (inferInstance : P.pairCoordinates.Presentation).separates
  let M := d.on_levi.pull hB Z
  refine ⟨M,d.on_levi.harishChandra hB hZ,d.on_levi.irreducible hB hi,
    ⟨LinearEquiv.refl ℂ Z.V,fun _ _ ↦ rfl⟩,?_⟩
  obtain ⟨t⟩ := d.right_induction hK hC hB Z Q.degree
  dsimp only
  rw [← d.degree]
  let f := linearMap t.hom
  have hf := injective_of_mono t.hom
  have he := (morphism_intertwines t.hom).1
  exact ⟨f,hf,he⟩

end ClassicalFPP.ProperThetaStableParabolic
