import SharedGK.Modules.Basic
import AlgebraicFPP.StandardPlaneRestriction

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
variable {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Matrices

open ABPTV CategoryTheory Langlands.HarishChandra
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

open SectionFour OrdinaryInduction
variable [R : P.pairCoordinates.Presentation]

variable {J l : Type} [Group J] [LieRing l] [LieAlgebra ℂ l]
  {Q : HarishChandraPair J l}

/-- Realization of the restricted standard series by paired planes.
This condition concerns only the inducing data and the standard module,
before passage to any irreducible quotient or choice of orientation. -/
def PairedStandardSeries (M : Matrices D (m+1) false) (ℓ : Fin (m+1) → ℕ)
    (C : ReflectionPair R.pair Q) (Y : GK.{0} Q) : Prop :=
  ∃ W : GK.{0} R.pair, M.IsStandardPlaneSubquotient (R := R) ℓ W ∧
    ∃ a : Representation.IntertwiningMap W.compactAction (Y.compactAction.comp C.i),
      Function.Surjective a ∧
      ∀ x v, a (W.lieAction (C.p x) v) = Y.lieAction x (a v)

/-- Each summand of the restricted quotient occurs as a subquotient
of the same series of planes. The projection to the first summand is
surjective since the two projections together give an isomorphism. -/
theorem PairedStandardSeries.summand {M : Matrices D (m+1) false} {ℓ : Fin (m+1) → ℕ}
    {C : ReflectionPair R.pair Q} {Y Z : GK.{0} Q} {X : GK.{0} R.pair}
    (h : M.PairedStandardSeries (R := R) ℓ C Y) (p : Y ⟶ Z) (hp : Epi p)
    (f : Representation.IntertwiningMap (Z.compactAction.comp C.i) X.compactAction)
    (hl : ∀ x v, f (Z.lieAction x v) = X.lieAction (C.p x) (f v))
    (hb : Function.Bijective (fun v ↦ (f v,f (Z.compactAction C.cosets.r v)))) :
    M.IsStandardPlaneSubquotient (R := R) ℓ X := by
  obtain ⟨W,hW,a,ha,hla⟩ := h
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨v,hv⟩ := hb.surjective (x,0)
    exact ⟨v,congrArg Prod.fst hv⟩
  obtain ⟨q,hq⟩ := C.quotient_after_restriction p hp a ha hla f hf hl
  exact hW.of_epi q hq

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
