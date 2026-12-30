import AlgebraicFPP.UnitaryBlockCentral
import AlgebraicFPP.UnitaryBlockReindex
import AlgebraicFPP.UnitaryAngularLine
import AlgebraicFPP.CompactCharacterFactor

/-! The ordinary compact character and the full infinitesimal character on each summand. -/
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

open ABPTV.CompactCharacter UnitarySection
variable (σ : d.SplitSlot ≃ (Fin p ⊕ Fin q))
  (hs : ∀ i, Sum.elim d.topBlock d.bottomBlock (σ i) = i.1)
  (u : ℝ) (k : Fin d.length)

local notation "m" => (d.block k).topSize + (d.block k).bottomSize
local notation "e₀" => blockAxes σ k hs
local notation "s₀" => (fun j ↦ UnitarySection.row p q ((e₀) j).val)

/-- A matrix summand of the inducing Levi, its compact subalgebra
and the two prescribed characters. -/
def angularFactor :
    Factor Q.levi where
  g := Matrix (Fin (m)) (Fin (m)) ℂ
  k := UnitarySection.compact (s₀)
  incl := Q.blockInclusion σ k hs
  j := (UnitarySection.compact (s₀)).incl
  ζ X := d.angularTrace u (C.lie (Q.blockInclusion σ k hs X.val).val)
  χ := matrixShiftedCartanCharacter (m) (lowerCartanProjection (m))
    (fun i ↦ (d.leviContent k : ℂ) + (d.splitExponent ⟨k,i⟩ : ℂ) - (u : ℂ))
  splits := Q.block_splitting (e₀)
  central := Q.block_central (e₀) _

variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Q.levi →ₗ⁅ℂ⁆ Module.End ℂ V}

theorem angularFactor_character (h : Q.HasBlockCharacter u ρ) :
    (Q.angularFactor σ hs u k).Character ρ := Q.character_in_any_axes h σ hs k

theorem angularFactor_vector (v : V)
    (h : ∀ (x : Q.levi) (a : Matrix (Fin p) (Fin p) ℂ) (b : Matrix (Fin q) (Fin q) ℂ),
      C.lie x.val = unitaryBlockDiagonal a b → ρ x v = d.angularTrace u (C.lie x.val) • v) :
    (Q.angularFactor σ hs u k).Angular ρ v := by
  intro X
  let Y : UnitarySection.compact (s₀) := X
  let x := Q.blockInclusion σ k hs Y.val
  have hm : C.lie x.val ∈ UnitarySection.compact (UnitarySection.row p q) := by
    change Q.blockRealization.matrix (Q.blockRealization.inclusion (e₀) Y.val) ∈ _
    rw [Q.blockRealization.matrix_inclusion]
    exact extend_compact (e₀) Y.property
  obtain ⟨a,b,he⟩ := (compact_iff _).mp hm
  exact h x a b he

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
