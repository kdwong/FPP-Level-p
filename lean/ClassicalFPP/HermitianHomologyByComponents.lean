import ClassicalFPP.HermitianRestrictionOnHomology

noncomputable section

open CategoryTheory Opposite WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u

variable {B 𝔤 k : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing k] [LieAlgebra ℂ k]
  {P : GKCoordinates B 𝔤} [P.Presentation] {K : GKCoordinates B k} [K.Presentation]
  (γP : PairConjugation P) (hC : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  (γK : PairConjugation K) (hK : EnvelopingCoaction.PreservesBracket K.adjoint)
  (ResK : Representations.{u} P ⥤ Representations.{u} K) [ResK.Additive] [ResK.PreservesHomology]

variable {Q M : Type*} [Category* Q] [Preadditive Q] [Category* M] [Preadditive M]
  (ResM : Q ⥤ M) (BP : Q ⥤ Representations.{u} P) (BK : M ⥤ Representations.{u} K)
  (ΓP : Q ⥤ Representations.{u} P) (ΓK : M ⥤ Representations.{u} K)
  (HQ : Qᵒᵖ ⥤ Q) (HM : Mᵒᵖ ⥤ M)
  [ResM.Additive] [BP.Additive] [BK.Additive] [ΓP.Additive] [ΓK.Additive]
  [HQ.Additive] [HM.Additive]

local notation "HP" => restrictedHermitianDualFunctor γP hC hP
local notation "HK" => restrictedHermitianDualFunctor γK hC hK

set_option maxHeartbeats 470000 in
set_option backward.isDefEq.respectTransparency false in
/-- A square of duality and restriction which commutes on every object
induces a commutative square on every homology object. -/
theorem dualRestrictionOnHomology_of_components
    (eP : (HP) ⋙ ResK ≅ ResK.op ⋙ (HK)) (eQ : HQ ⋙ ResM ≅ ResM.op ⋙ HM)
    (eB : BP ⋙ ResK ≅ ResM ⋙ BK) (eZ : ΓP ⋙ ResK ≅ ResM ⋙ ΓK)
    (δP : BP.op ⋙ (HP) ≅ HQ ⋙ ΓP) (δK : BK.op ⋙ (HK) ≅ HM ⋙ ΓK)
    (h : ∀ X : Q,
      (ResK.map (δP.hom.app (op X)) ≫ eZ.hom.app (HQ.obj (op X))) ≫
        ΓK.map (eQ.hom.app (op X)) =
      (eP.hom.app (op (BP.obj X)) ≫ (HK).map (eB.inv.app X).op) ≫
        δK.hom.app (op (ResM.obj X)))
    (J : ChainComplex Q ℕ) (n : ℕ) :
    DualRestrictionOnHomology
      γP hC hP l hl h₁ γK hK ResK ResM BP BK ΓP ΓK HQ HM eP eQ eB eZ δP δK J n := by
  refine dualRestrictionOnHomology_of_complex
    γP hC hP l hl h₁ γK hK ResK ResM BP BK ΓP ΓK HQ HM eP eQ eB eZ δP δK J n ?_
  intro J₀ U U₀ V V₀ W g g₀ b z p f d
  exact HomologicalComplex.hom_ext _ _ fun j ↦ h (J.X j)

end ClassicalFPP.Representations
