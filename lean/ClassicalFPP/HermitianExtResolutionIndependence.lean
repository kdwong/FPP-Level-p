import ClassicalFPP.HermitianExtNaturality

noncomputable section

open CategoryTheory Opposite WithConv ClassicalFPP.RationalComodule ClassicalFPP.CompactHecke

namespace ClassicalFPP.Representations

set_option allowUnsafeReducibility true in
attribute [local irreducible] hermitianExtTransposeEquiv

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  [HasExt.{u} (Representations.{u} P)]
  (X T : Representations.{u} P) (R S : ProjectiveResolution X)

local notation "D" => restrictedHermitianDualFunctor γ hB hP

set_option backward.isDefEq.respectTransparency false in
/-- The actual Hermitian transpose on Ext is independent of the chosen projective resolution. -/
theorem hermitianExtTransposeEquiv_resolution (n : ℕ) :
    hermitianExtTransposeEquiv γ hB hP l hl h₁ X T R n =
      hermitianExtTransposeEquiv γ hB hP l hl h₁ X T S n := by
  let φ : ProjectiveResolution.Hom R S (𝟙 X) :=
    { hom := ProjectiveResolution.lift (𝟙 X) R S
      hom_f_zero_comp_π_f_zero := by
        rw [ChainComplex.single₀_map_f_zero]
        exact ProjectiveResolution.lift_commutes_zero (𝟙 X) R S }
  apply AddEquiv.ext
  intro ξ
  have h := hermitianExtTransposeEquiv_naturality_left γ hB hP l hl h₁ X T R S (𝟙 X) φ n ξ
  have hd : (D).map (𝟙 X).op = 𝟙 ((D).obj (op X)) := (D).map_id (op X)
  have hp (η : Abelian.Ext T ((D).obj (op X)) n) :
      extPostcomposition (R := ℤ) (𝟙 ((D).obj (op X))) T n η = η :=
    Abelian.Ext.comp_mk₀_id η
  have hq (η : Abelian.Ext X ((D).obj (op T)) n) :
      extPrecomposition (R := ℤ) (𝟙 X) ((D).obj (op T)) n η = η :=
    Abelian.Ext.mk₀_id_comp η
  rw [hd, hp, hq] at h
  exact h

end ClassicalFPP.Representations
