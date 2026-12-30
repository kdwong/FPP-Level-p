import ClassicalFPP.SectionFiveQuaternionicOrdinaryFullCoefficientCoordinates
import ClassicalFPP.SectionFiveQuaternionicOrdinaryReciprocity

/-! The relative ordinary induction datum and its zero-parameter module. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open CategoryTheory ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData

/-- Relative inducing data between two specified Levi subalgebras, with
the original inclusions, projections and compact-coordinate identity. -/
structure OrdinaryKnappSteinCoarseStage {A B C g : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
    (P : GKCoordinates A g) [P.Presentation] (coarse fine : LieSubalgebra ℂ g)
    (Kc : GKCoordinates B coarse) [Kc.Presentation] (Kf : GKCoordinates C fine) [Kf.Presentation]
    (Nc : OrdinaryInduction.NormalizedData P Kc)
    (Nf : OrdinaryInduction.NormalizedData P Kf) where
  inner : OrdinaryInduction.NormalizedData (A := B) (B := C)
    (g := coarse) (l := fine) Kc Kf
  coarse_bracket : EnvelopingCoaction.PreservesBracket Kc.adjoint
  fineInclusion : Nf.parabolicData.parabolic →ₗ⁅ℂ⁆ Nc.parabolicData.parabolic
  fineInclusion_val : ∀ X, (fineInclusion X).val = X.val
  inner_parabolic : inner.parabolicData.parabolic = Nf.parabolicData.parabolic.comap coarse.incl
  inner_projection : ∀ X : inner.parabolicData.parabolic,
    (inner.parabolicData.projection X).val =
      (Nf.parabolicData.projection ⟨X.val.val, by
        change X.val ∈ Nf.parabolicData.parabolic.comap coarse.incl
        rw [← inner_parabolic]
        exact X.property⟩).val
  compact_square : ∀ z : A,
    inner.parabolicData.compact.coordinate (Nc.parabolicData.compact.coordinate z) =
      Nf.parabolicData.compact.coordinate z
  zeroCharacter : PairCharacter inner.parabolicData.parabolicPair
  zeroCharacter_value : zeroCharacter.value = 1
  zeroCharacter_differential : ∀ X, zeroCharacter.differential X = 0

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification

local notation "L[" c "]" => quaternionicResidualOrdinaryLevi s m c
local notation "Lp[" c "]" => quaternionicResidualOrdinaryLeviPair s m c
local notation "N[" c "]" => quaternionicResidualOrdinaryNormalizedData s m c
local notation "d₀" => quaternionicResidualRegularParameters s
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The ordinary parabolic in the coarser quaternionic Levi, with its original inclusions. -/
abbrev QuaternionicOrdinaryCoarseStage (c : Fin s → ℝ) :=
  OrdinaryKnappSteinCoarseStage
    (A := ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s)
    (B := quaternionicResidualOrdinaryCompactCoordinates s m c)
    (C := quaternionicResidualOrdinaryCompactCoordinates s m d₀)
    (g := ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε)
    («P» := (P).pairCoordinates) (coarse := L[c]) (fine := L[d₀])
    (Kc := Lp[c]) (Kf := Lp[d₀]) (Nc := N[c]) (Nf := N[d₀])

/-- The actual zero-parameter induction in the coarse Levi, with the
compensated finite quaternionic coefficient. -/
def quaternionicCoarseZeroInduction (c : Fin s → ℝ)
    (stage : QuaternionicOrdinaryCoarseStage s m c) (lam : Fin s → ℕ) :
    Representations.{0} Lp[c] :=
  (stage.inner.parameterFunctor stage.zeroCharacter stage.coarse_bracket).obj
    (quaternionicResidualOrdinaryNormalizedCoefficient s m lam 0)

end ClassicalFPP.SectionFive
