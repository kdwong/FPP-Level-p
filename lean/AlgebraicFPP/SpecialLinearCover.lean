import SharedGK.Modules.Basic
import AlgebraicFPP.LinearProductCover
import AlgebraicFPP.UnitaryMatrixColumns
import AlgebraicFPP.CartanInclusionReal
import AlgebraicFPP.RationalMatrixBasis
import AlgebraicFPP.InflatedRealAdjoint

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

namespace ClassicalFPP.ABPTV.InvariantDifferentials
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra CompactFactor SectionNine
variable {A g J : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Fintype J] [DecidableEq J] [Nonempty J]
  (P : CartanPair A g) (K : CompactRealization A) (M : MatrixRealization (ℂ ⊗[ℝ] g) J)
local notation "γ" => CoordinateConjugation.complexification A

theorem column_conjugation (L : CompactColumnData J)
    (hP : P.AdjointDefinedOverReal)
    (hr : ∀ X : P.k, M.φ (complexificationConjugation g X.val) = -(M.φ X.val).conjTranspose) :
    ∀ t u, tangentMatrix L.d L.b u = M.φ (P.inclusion t) →
      tangentMatrix L.d L.b ((CoordinateConjugation.complexification L.B).tangent u) =
        M.φ (P.inclusion ((γ).tangent t)) := by
  intro t u hu
  have ht : P.inclusion t ∈ P.k := by
    rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)]
    exact ⟨t,rfl⟩
  rw [L.real,hu,← inclusion_real P hP]
  exact (hr ⟨_,ht⟩).symm

include K in
/-- On a connected compact cover the full defining representation
of a special linear Lie algebra integrates. The Cartan involution
is needed only through skew adjointness on the real compact algebra. -/
theorem exists_linear_cover
    (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (hP : P.AdjointDefinedOverReal)
    (hr : ∀ X : P.k, M.φ (complexificationConjugation g X.val) = -(M.φ X.val).conjTranspose) :
    ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℝ B)
      (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)) (_ : CompactRealization B)
      (p : Inflation A B) (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] B) (J → ℂ)),
      (∀ x : ℂ ⊗[ℝ] B, x*x = x → x = 0 ∨ x = 1) ∧
      (p.upstairs P).AdjointDefinedOverReal ∧
      letI := d
      ∀ X, (M.φ ((p.upstairs P).inclusion X)).toLin' = lieAction (J → ℂ) X := by
  let L := compactColumnData J
  have h := column_conjugation P M L hP hr
  obtain ⟨B,b₁,b₂,b₃,K',p,d,hk',hd⟩ :=
    linear_product_cover P M L.d L.b K L.K hk L.bijective h
  obtain ⟨d',hd'⟩ := comodule_in_basis d L.b
  letI := d
  letI := d'
  refine ⟨B,b₁,b₂,b₃,K',p,d',hk',p.real_adjoint K K' hP,fun X ↦ ?_⟩
  exact ((hd' X).trans (congrArg (fun m : Matrix J J ℂ ↦ m.toLin') (hd X))).symm

end ClassicalFPP.ABPTV.InvariantDifferentials
