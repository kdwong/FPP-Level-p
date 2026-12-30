import AlgebraicFPP.UnitaryPrincipalWeight
import AlgebraicFPP.UnitaryCompactProjection

/-! The scalar angular line is a lowest compact type of the ordinary series. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q

/-- A one-dimensional compact type of least norm. We compare with
every occurring dominant integral torus weight, which in particular
includes the highest weights of all occurring compact types. -/
def LowestCompactLine (hd : d.IsValid) (Z : Representations.{0} Q.leviPair) (v : Z.V) : Prop :=
  v ≠ 0 ∧
  (∀ T, ∃ c : ℂ, Z.action (Q.leviPair.inclusion T) v = c • v) ∧
  ∃ μ : d.BlockWeight, (∀ k, (μ k).IsDominantIntegral) ∧
    (∀ (X : Q.levi) (a : Fin (p+q) → ℂ), C.lie X.val = diagonal a →
      Z.action X v = d.blockWeightEval hd μ a • v) ∧
    ∀ ν : d.BlockWeight, (∀ k, (ν k).IsDominantIntegral) → Q.HasBlockWeight hd Z ν →
      (∑ k, (μ k).cost) ≤ ∑ k, (ν k).cost

theorem angular_lowest (hd : d.IsValid) (Z : Representations.{0} Q.leviPair)
    (hZ : Q.IsPrincipalSeries Z) (v : Z.V) (hv : v ≠ 0)
    (hχ : ∀ (X : Q.levi) (a : Matrix (Fin p) (Fin p) ℂ)
      (b : Matrix (Fin q) (Fin q) ℂ), C.lie X.val = unitaryBlockDiagonal a b →
        Z.action X v = d.angularTrace 0 (C.lie X.val) • v) :
    Q.LowestCompactLine hd Z v := by
  refine ⟨hv,?_,d.angularRow,d.angularRow_integral hd,?_,?_⟩
  · intro T
    obtain ⟨a,b,h⟩ := (UnitarySection.compact_iff _).mp
      ((Q.compact_levi (Q.leviPair.inclusion T)).mp ⟨T,rfl⟩)
    exact ⟨_,hχ _ a b h⟩
  · exact Q.angular_weight_vector hd Z v hχ
  intro ν hν hocc
  exact Finset.sum_le_sum fun k _ ↦ d.angularRow_minimal hd k (ν k) (hν k)
    (Q.principal_weight_sum hd Z hZ ⟨v,hv,hχ⟩ ν hocc k)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
