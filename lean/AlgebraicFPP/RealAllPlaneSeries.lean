import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignSeries
import AlgebraicFPP.RealBalancedPlaneOrientation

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
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices




open ABPTV CategoryTheory Langlands.HarishChandra
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

open SectionFour OrdinaryInduction
variable [R : P.pairCoordinates.Presentation]

/-- The ordinary standard module before separation of the two orientations.
The Cartan eigenvalues include all the independently signed plane weights. -/
def IsAllPlaneSubquotient (M : Matrices D (m+1) false) (ℓ : Fin (m+1) → ℕ)
    (X : GK.{0} R.pair) : Prop :=
  ∃ (B l : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B) (_ : LieRing l) (_ : LieAlgebra ℂ l)
    (L : GKCoordinates B l) (_ : L.Presentation) (N : NormalizedData P.pairCoordinates L)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (e : Module.Basis (PlaneSigns (m+1) × (Fin (m+1) → ℕ)) ℂ Z.V)
    (hle : ∀ H : D.h, H.val.val ∈ N.parabolicData.parabolic),
    PlaneSigns.PlaneActions Z e ∧
    N.parabolicData.parabolic.toSubmodule ⊔ P.pairCoordinates.inclusion.range.toSubmodule = ⊤ ∧
    (∀ (H : D.h) s b, (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action
      ⟨H.val.val,hle H⟩ (e (s,b)) =
        (∑ i, (M.q H i * s.val i) * ((ℓ i : ℂ) + 2 * b i)) • e (s,b)) ∧
    X.IsSubquotient ((N.parameterFunctor χ P.preservesBracket).obj Z)

theorem IsAllPlaneSubquotient.paired {M : Matrices D (m+1) false}
    {ℓ : Fin (m+1) → ℕ} {X : GK.{0} R.pair}
    (h : M.IsAllPlaneSubquotient (R := R) ℓ X) :
    M.IsPairedPlaneSubquotient (R := R) ℓ X := by
  obtain ⟨B,l,c,d,r,t,L,w,N,χ,Z,e,hle,ha,hspan,hact,hx⟩ := h
  exact paired_series_of_planes (M := M) N χ Z e ha hle hspan ℓ hact X hx

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
