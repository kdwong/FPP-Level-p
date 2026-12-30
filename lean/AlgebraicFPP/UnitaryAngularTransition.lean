import AlgebraicFPP.UnitaryAngularByUnits

/-! The exact transition coefficient for either orientation of a parallelogram. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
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
open UnitaryDeterminant

variable (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "a₀" => paired d Q.order k
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V} {v : V} {b b' : Fin d.length → Bool}

/-- Reversal of a parallelogram by a determinant in the enveloping
algebra. The new angular vector belongs to every Lie submodule containing
the old one. Its evaluation is independent of the other blocks. -/
theorem angular_transition (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hne : b k ≠ b' k) (he : ∀ l, l ≠ k → b l = b' l)
    (hv : Q.AngularVector b ρ v) (f : V →ₗ[ℂ] ℂ) (hf : Q.BorelEvaluation ρ f) :
    ∃ w : V, Q.AngularVector b' ρ w ∧
      f w = (∏ i, ((d.block k).exponent i : ℂ)) * f v ∧
      ∀ U : Submodule ℂ V, (∀ x u, u ∈ U → ρ x u ∈ U) → v ∈ U → w ∈ U := by
  obtain ⟨s,hs,ho,ho'⟩ := opposite_parallelogram_offsets k hk hne
  have hb := balanced d k hd hk
  obtain ⟨L,hL,hf',h₁,h₂,h₃⟩ := Q.lower_balanced k hb hv hs ho f hf
  refine ⟨L v,Q.angular_vector_of_units k hb hs ?_ ?_
    (Q.angular_complement k hv he s L h₃),hf',?_⟩
  · intro i j
    rw [h₁ i j,Q.oriented_definite_weight k b' hs,ho',sub_eq_add_neg]
    split <;> simp
  · intro i j
    rw [h₂ i j,Q.oriented_definite_weight k b' (s := -s) (by rw [neg_mul_neg,hs]),
      mul_neg,ho',neg_neg]
    split <;> simp
  intro U hU hu
  exact maps_submodule hL U (fun i j ↦ hU _) v hu

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
