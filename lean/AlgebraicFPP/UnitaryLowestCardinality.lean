import AlgebraicFPP.UnitaryDistinctOrientations
import AlgebraicFPP.UnitaryAllLowest

/-! A parametrization and count of the lowest compact types of the simple unitary constituent. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {X : Representations.{0} P}
open Representations UnitarySection

/-- Each independent choice of a sign on a parallelogram with
strictly positive exponents gives one lowest type, and conversely. -/
def lowestEquiv (std : C.IsStandard) (hd : d.IsValid) :
    (d.PositiveParallelogram → Bool) ≃ {μ : UnitaryWeight p q // F.IsLowest d μ} := by
  let f (u : d.PositiveParallelogram → Bool) : {μ : UnitaryWeight p q // F.IsLowest d μ} :=
    ⟨(d.orient (d.extendPositive u)).lowestWeight,
      (lowest_iff_oriented std hd _).mpr ⟨_,rfl,d.extendPositive_wall u⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro u v he
    exact d.positive_lowest_injective hd (congrArg Subtype.val he)
  rintro ⟨μ,hμ⟩
  obtain ⟨s,rfl,hs⟩ := (lowest_iff_oriented std hd μ).mp hμ
  exact ⟨fun k ↦ s k.val,
    Subtype.ext (congrArg UnitaryBlockDatum.lowestWeight (d.orient_restrict_positive hd s hs).symm)⟩

/-- If there are r parallelograms all of whose exponents are
positive, the selected module has exactly 2^r lowest compact types. -/
theorem card_lowest (std : C.IsStandard) (hd : d.IsValid) :
    Nat.card {μ : UnitaryWeight p q // F.IsLowest d μ} =
      2 ^ Fintype.card d.PositiveParallelogram := by
  rw [Nat.card_congr (lowestEquiv std hd).symm,Nat.card_eq_fintype_card,
    Fintype.card_fun,Fintype.card_bool]

end UnitaryMatrixCoordinates

end ClassicalFPP
