import SharedGK.Modules.Basic
import AlgebraicFPP.OddRestrictedLowest
import AlgebraicFPP.RealPartitionPlanes

/-! Restriction of the lowest orthogonal type in the odd and even cases. -/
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
variable {n m : ℕ} {odd : Bool}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices

open CategoryTheory Langlands.HarishChandra ABPTV
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {N : ℕ}

/-- The possible highest weights on the identity component.
The two choices in even dimension differ in the last coordinate. -/
def RestrictedType (M : Matrices D n odd) (hn : n ≤ N)
    (μ : Fin N → ℕ) (σ : CompactType A₀) : Prop :=
  match odd, n, M, hn with
  | true, _, L, h => D.IsHighestWeight σ (weight L.q (row (restrictRow h μ)))
  | false, _ + 1, L, h => L.Constituent (restrictRow h μ) σ
  | false, 0, _, _ => False

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}
    (C : BottomLayerCartan D Q)
    (R : P.pairCoordinates.Presentation) (X : HC.{0} R.pair)
    {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
    {S : GKCoordinates (ℂ ⊗[ℝ] A) l} (U : S.Presentation) (Z : HC.{0} U.pair)

include C in
/-- For a short partition μ the indicated restriction rule implies
minimality of every compact constituent of the full orthogonal type. -/
theorem restricted_lowest (M : Matrices D n odd)
    (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
    (hN : N = 2*n + odd.toNat) (hle : n ≤ N) {μ : Fin N → ℕ}
    (hm : Admissible N μ) (hs : column μ 1 ≤ n)
    {δ : CompactType A₀} (hδ : D.IsHighestWeight δ (weight M.q (planeRow hN μ)))
    (hl : D.IsLowest (inCoordinates (P := P.pairCoordinates) R X).coaction δ)
    (j : R.K →* U.K)
    (J₀ : Representation.IntertwiningMap (Z.obj.compactAction.comp j) X.obj.compactAction)
    (hJ : Function.Injective J₀)
    (τ : CompactType A) (hτ : τ.Occurs (inCoordinates U Z).coaction)
    (hb : ∀ σ : CompactType A₀, ∀ f : Representation.IntertwiningMap (R.action σ.action)
      ((U.action τ.action).comp j), f.toLinearMap ≠ 0 → M.RestrictedType hle μ σ)
    (σ : CompactType A₀) (f : Representation.IntertwiningMap (R.action σ.action)
      ((U.action τ.action).comp j)) (hf : f.toLinearMap ≠ 0) :
    D.IsLowestJoint R X.obj.toJointRepresentation σ := by
  rw [planeRow_restrictRow hN hle hm hs] at hδ
  cases odd with
  | true =>
    exact lowest_of_constant_restriction C R X U Z hδ hl j J₀ hJ τ hτ hb σ f hf
  | false =>
    have hn' := hn.resolve_right (by decide)
    cases n with
    | zero => omega
    | succ m =>
      exact M.lowest_of_orthogonal_restriction C R X U Z hD hn' hδ hl j J₀ hJ τ hτ hb σ f hf

end Matrices
end TypeBD
end ClassicalFPP.SectionNine
