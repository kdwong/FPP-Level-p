import AlgebraicFPP.Symplectic.QuaternionicCompactChange

/-! Compact isomorphisms of associated quaternionic standard modules. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinaryNormalizedData quaternionicResidualOrdinarySymmetricCoefficient

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) := isKilling_complexification

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberStandardFamily quaternionicChamberStandardModule
  quaternionicResidualOrdinaryStandardModule CartanPair.CompactEquivalent
set_option allowUnsafeReducibility true in
attribute [local irreducible] CartanPair.ordinaryMember OrdinaryInduction.NormalizedData.parameterFunctor
  quaternionicResidualOrdinaryNormalizedData quaternionicResidualOrdinarySymmetricCoefficient

/-- At the zero exponent each chamber change is regular in both directions.
The cocycle gives an isomorphism there. On restricting to the compact group
the fixed inducing evaluation identifies each chamber with its zero fibre. -/
theorem quaternionic_chamber_compact_equiv (h : QuaternionicStandardIntertwinersStatement.{0})
    {Λ : Type*} (lam : Fin s → ℕ) (x : Λ → Fin s → ℝ) :
    ∀ v a b,
    let X := quaternionicChamberStandardFamily s m lam x v a
    let Y := quaternionicChamberStandardFamily s m lam x v b
    letI := X.coaction
    letI := Y.coaction
    ∃ j : TauCeti.Comodule.Hom ℂ
        (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) X.V Y.V,
      Function.Bijective j := by
  intro v a b X Y
  let e := Classical.choice (quaternionic_zero_exchange s m h lam a b)
  let T := quaternionicChamberStandardFamily s m lam (fun _ : Unit ↦ 0) ()
  exact CartanPair.compactEquivalent_through_iso
    (P := originalQuaternionicSymplecticCartanPair (s + m) s)
    (X := X) (Y := Y) (X' := T a) (Y' := T b)
    (quaternionic_compact_change s m (quaternionicChamberDegrees a lam)
      (quaternionicChamberExponents a (x v)) (quaternionicChamberExponents a 0))
    e
    (quaternionic_compact_change s m (quaternionicChamberDegrees b lam)
      (quaternionicChamberExponents b 0) (quaternionicChamberExponents b (x v)))

end ClassicalFPP.SectionFive
