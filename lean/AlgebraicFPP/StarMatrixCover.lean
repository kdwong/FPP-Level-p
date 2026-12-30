import SharedGK.Modules.Basic
import AlgebraicFPP.StarCoverProjection
import AlgebraicFPP.StarGraphConjugation
import AlgebraicFPP.OrthogonalMatrixSpinCover
import AlgebraicFPP.UnitaryMatrixColumns

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open ABPTV SectionSeven SectionSix LieAlgebra Matrix
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ} (C : StarCoordinates D n)

local notation "I" => Fin n ⊕ Fin n
local notation "γ" => CoordinateConjugation.complexification A

open CompactFactor

/-- On a connected finite covering of the compact group, the defining
matrix action, the signed diagonal torus, and the real conjugation are
realized simultaneously. -/
theorem matrix_cover [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (K : CompactRealization A) (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (hP : P.AdjointDefinedOverReal) (M : RealMatrixCoordinates P n) (h : C.phi = M.phi)
    (hD : D.HasKillingNorm) (T : SpinTorus D C.axes) :
    ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℝ B)
      (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)) (_ : CompactRealization B)
      (p : Inflation A B),
      (∀ x : ℂ ⊗[ℝ] B, x*x = x → x = 0 ∨ x = 1) ∧
      Nonempty (DefiningProjection (p.upstairs P) C.phi) := by
  let L := compactColumnData (Fin n ⊕ Fin n)
  obtain ⟨f,hf,ht⟩ := L.torus (signedAxis (n := n))
  have hr : ∀ t u, tangentMatrix L.d L.b u = (C.phi (P.inclusion t)).val →
      tangentMatrix L.d L.b ((CoordinateConjugation.complexification L.B).tangent u) =
        (C.phi (P.inclusion ((γ).tangent t))).val := by
    intro t u hu
    rw [L.real,hu,C.compact_tangent_adjoint hP M h t]
  obtain ⟨B,b₁,b₂,b₃,K',p,d',hk',⟨T'⟩,hd⟩ :=
    orthogonal_spin_cover P (orthogonalPairingMatrix (opposite (n := n))) C.phi
      L.d L.b T K L.K hk L.bijective hr f hf
      (fun i ↦ (ht i).trans (C.signed_axis_double i).symm)
  exact ⟨B,b₁,b₂,b₃,K',p,hk',
    C.defining_projection_on_cover p d' L.b hD T' hk' K'.algebraicPoints K'.linearlyReductive hd⟩

end ClassicalFPP.SectionEight.StarCoordinates
