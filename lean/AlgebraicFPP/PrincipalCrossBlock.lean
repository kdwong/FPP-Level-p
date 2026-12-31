import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalUnpaired
import AlgebraicFPP.OrthogonalTailInclusion
import AlgebraicFPP.SupportedFactorProjection

/-! The unpaired Cartan coordinate is unchanged by passage to a tail. -/
noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option Elab.async false
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor TauCeti.Comodule Langlands.LinearAlgebraicGroups
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionSeven
variable {a b r t ε δ : ℕ} (hr : r ≤ a) (ht : t ≤ b)
local notation "j₀" => tailAxes (ε := ε) (δ := δ) hr ht
local notation "M" j:arg k:arg u:arg =>
  @signatureUnpairedCrossMatrix (Fin ε) (Fin j) (Fin δ) (Fin k) u

theorem unpaired_cross_support (u : Fin ε × Fin δ → ℂ) :
    Supported (Set.range (j₀)) (M a b u) := by
  rintro ((i|i|i)|(i|i|i)) ((j|j|j)|(j|j|j)) h <;>
    try exact False.elim (h rfl)
  · exact ⟨⟨.inl (.inl i),rfl⟩,⟨.inr (.inl j),rfl⟩⟩
  · exact ⟨⟨.inr (.inl i),rfl⟩,⟨.inl (.inl j),rfl⟩⟩

theorem unpaired_cross_submatrix (u : Fin ε × Fin δ → ℂ) :
    (M a b u).submatrix (j₀) (j₀) = M r t u := by
  apply Matrix.ext
  rintro ((i|i|i)|(i|i|i)) ((j|j|j)|(j|j|j)) <;> rfl

#print axioms unpaired_cross_support
#print axioms unpaired_cross_submatrix
end ClassicalFPP.SectionSix
