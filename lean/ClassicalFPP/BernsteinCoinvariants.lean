import ClassicalFPP.TrivialTensorRestriction
import ClassicalFPP.BernsteinCommonAdjunction
import ClassicalFPP.TrivialCompactLocalUnit
import ClassicalFPP.PairTensorCoinvariantAdjunction
import Mathlib.CategoryTheory.Adjunction.Unique

noncomputable section
open CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule

namespace ClassicalFPP.PairHecke
universe u
variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hB : AlgebraicPointsSeparate B)

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "hW" => hasCommonCompactUnit_trivial D hD hDfin hP
local notation "c" => restrictCompactTrivialNatIso r hB

/-- Bernstein induction followed by simultaneous coinvariants is left adjoint to trivial coefficients. -/
def bernsteinCoinvariantAdjunction : (Ind) ⋙ coinvariantFunctor P ⊣ trivialCoefficientsFunctor Q :=
  (bernsteinCommonAdjunction D hD hDfin S hS hSfin r hP hQ
    (coinvariantAdjunction P) (hW)).ofNatIsoRight (c)

/-- Simultaneous coinvariants of Bernstein induction equal the inducing coinvariants. -/
def bernsteinCoinvariantIso : (Ind) ⋙ coinvariantFunctor P ≅ coinvariantFunctor Q :=
  (bernsteinCoinvariantAdjunction D hD hDfin S hS hSfin r hP hQ hB).leftAdjointUniq
    (coinvariantAdjunction Q)

set_option backward.isDefEq.respectTransparency false in
/-- The coinvariant comparison induces ordinary Bernstein reciprocity on maps to trivial coefficients. -/
theorem bernsteinCoinvariantIso_reciprocity (X : Representations.{u} Q) (W : ModuleCat.{u} ℂ)
    (f : coinvariantSpace X ⟶ W) :
    bernsteinHomEquivOfCommonUnit D hD hDfin S hS hSfin r hP hQ
        (trivialCoefficients P W) (hW W) X
        ((coinvariantAdjunction P).homEquiv ((Ind).obj X) W
          ((bernsteinCoinvariantIso D hD hDfin S hS hSfin r hP hQ hB).hom.app X ≫ f)) ≫
        (c).hom.app W = (coinvariantAdjunction Q).homEquiv X W f := by
  let A := bernsteinCoinvariantAdjunction D hD hDfin S hS hSfin r hP hQ hB
  let B := coinvariantAdjunction Q
  have h : A.homEquiv X W ((A.leftAdjointUniq B).hom.app X ≫ f) = B.homEquiv X W f := by
    rw [Adjunction.homEquiv_naturality_right,
      Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]
  dsimp only [A, bernsteinCoinvariantAdjunction] at h
  rw [Adjunction.homEquiv_ofNatIsoRight_apply] at h
  simp only [bernsteinCommonAdjunction, Adjunction.mkOfHomEquiv_homEquiv] at h
  exact h

end ClassicalFPP.PairHecke
