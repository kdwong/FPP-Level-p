import AlgebraicFPP.UnitaryCentralAxis
import AlgebraicFPP.UnitaryAngularEvaluation
import AlgebraicFPP.UnitaryAngularLine
import AlgebraicFPP.UnitaryRowSupport

/-! The compact support of the principal series has a fixed trace on every labelled block. -/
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

/-- Occurrence of a compact torus weight, tested on all diagonal
elements of the defining Cartan. -/
def HasBlockWeight (hd : d.IsValid) (Z : Representations.{0} Q.leviPair)
    (μ : d.BlockWeight) : Prop :=
  ∃ v : Z.V, v ≠ 0 ∧ ∀ (X : Q.levi) (a : Fin (p+q) → ℂ),
    C.lie X.val = diagonal a → Z.action X v = d.blockWeightEval hd μ a • v

/-- The angular character gives the compact torus weight made up
of its constant rows. -/
theorem angular_weight_vector (hd : d.IsValid) (Z : Representations.{0} Q.leviPair)
    (v : Z.V) (hχ : ∀ (X : Q.levi) (a : Matrix (Fin p) (Fin p) ℂ)
      (b : Matrix (Fin q) (Fin q) ℂ), C.lie X.val = unitaryBlockDiagonal a b →
        Z.action X v = d.angularTrace 0 (C.lie X.val) • v)
    (X : Q.levi) (a : Fin (p+q) → ℂ) (ha : C.lie X.val = diagonal a) :
    Z.action X v = d.blockWeightEval hd d.angularRow a • v := by
  have hm : C.lie X.val ∈ UnitarySection.compact (UnitarySection.row p q) := by
    rw [ha]
    exact fun i j e ↦ diagonal_apply_ne _ (fun h ↦ e (congrArg (UnitarySection.row p q) h))
  obtain ⟨U,V,hUV⟩ := (UnitarySection.compact_iff _).mp hm
  rw [hχ _ U V hUV,ha,d.angular_eval hd]

theorem angular_weight (hd : d.IsValid) (Z : Representations.{0} Q.leviPair)
    (h : Q.HasAngularLine 0 Z.action) : Q.HasBlockWeight hd Z d.angularRow := by
  obtain ⟨v,hv,hχ⟩ := h
  exact ⟨v,hv,Q.angular_weight_vector hd Z v hχ⟩

/-- Each individual central character fixes the sum of the two
rows of every occurring weight on that block. -/
theorem principal_weight_sum (hd : d.IsValid) (Z : Representations.{0} Q.leviPair)
    (hZ : Q.IsPrincipalSeries Z) (hθ : Q.HasAngularLine 0 Z.action)
    (μ : d.BlockWeight) (hμ : Q.HasBlockWeight hd Z μ) (k : Fin d.length) :
    UnitaryBlockDatum.coordinateSum (μ k) =
      ((d.block k).topSize + (d.block k).bottomSize : ℝ) * d.leviContent k := by
  obtain ⟨X,hX,hb,hc⟩ := Q.central_axis k
  have h (ν : d.BlockWeight) (hν : Q.HasBlockWeight hd Z ν) :
      (UnitaryBlockDatum.coordinateSum (ν k) : ℂ) =
        Q.inducingDifferential ⟨X.val,hb⟩ := by
    obtain ⟨v,hv,he⟩ := hν
    have h' := he X (d.centralAxis k) hX
    rw [Q.scalar_on_series Z hZ X hb hc,d.blockWeightEval_centre] at h'
    exact (smul_left_injective ℂ hv) h'.symm
  rw [← d.angularRow_sum hd k]
  exact Complex.ofReal_injective
    ((h μ hμ).trans (h d.angularRow (Q.angular_weight hd Z hθ)).symm)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
