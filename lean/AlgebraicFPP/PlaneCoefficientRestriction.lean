import SharedGK.Modules.Basic
import AlgebraicFPP.OrdinaryCoefficientSubspace
import AlgebraicFPP.PlaneSignSubmodules
import AlgebraicFPP.RealPairedPlaneSubquotient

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

variable {M : Matrices D (m+1) false}


open ABPTV CategoryTheory Langlands.HarishChandra
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

open SectionFour OrdinaryInduction
variable [R : P.pairCoordinates.Presentation]
variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates B l} [L.Presentation] (N : NormalizedData P.pairCoordinates L)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (e : Module.Basis (PlaneSigns (m+1) × (Fin (m+1) → ℕ)) ℂ Z.V)
    (ha : PlaneSigns.PlaneActions Z e)
    (hle : ∀ H : D.h, H.val.val ∈ N.parabolicData.parabolic)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.pairCoordinates.inclusion.range.toSubmodule = ⊤)

include hspan in
/-- Ordinary induction on one parity of the inducing coefficient has
the asserted plane weights in coordinates adapted to that parity. -/
theorem plane_series_of_part (b : Bool) (ℓ : Fin (m+1) → ℕ)
    (hact : ∀ (H : D.h) (s : Signs (m+1)) (a : Fin (m+1) → ℕ),
      (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action
        ⟨H.val.val,hle H⟩ (e (PlaneSigns.sector b s,a)) =
      (∑ i, (M.q H i * s.val i) * ((ℓ i : ℂ) + 2 * a i)) • e (PlaneSigns.sector b s,a)) :
    M.IsPlaneSubquotient (R := R) ℓ ((N.parameterFunctor χ P.preservesBracket).obj
      (GK.submodule (X := Z) (ha.part b))) := by
  let Y := GK.submodule (X := Z) (ha.part b)
  let I := (N.parameterFunctor χ P.preservesBracket).obj Y
  refine ⟨B,l,_,_,_,_,L,_,N,χ,Y,PlaneSigns.basis e b,hle,hspan,?_,I,𝟙 I,𝟙 I,
    inferInstance,inferInstance⟩
  intro H s a
  refine N.coefficient_in_subspace χ (Z := Z) (ha.part b)
    ⟨H.val.val,hle H⟩ (PlaneSigns.basis e b (s,a)) _ ?_
  change (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action
      ⟨H.val.val,hle H⟩ (PlaneSigns.basis e b (s,a)).val =
    (∑ i, (M.q H i * s.val i) * ((ℓ i : ℂ) + 2 * a i)) • (PlaneSigns.basis e b (s,a)).val
  rw [PlaneSigns.basis_coe]
  exact hact H s a

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
