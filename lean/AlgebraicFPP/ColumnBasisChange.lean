import SharedGK.Modules.Basic
import AlgebraicFPP.DoubledColumnTorus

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

namespace ClassicalFPP.CompactFactor
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open ABPTV SectionSeven

variable {B J V : Type} [CommRing B] [HopfAlgebra ℝ B]
  [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] B) V) (b : Basis J ℂ V)
local notation "A" => ℂ ⊗[ℝ] B
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B)
local notation "G" => WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ)

variable {I : Type} [Fintype I] [DecidableEq I] (e : J ≃ I)

theorem tangentMatrix_reindex (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B)) :
    tangentMatrix d (b.reindex e) D = Matrix.reindex e e (tangentMatrix d b D) := by
  letI := d
  ext i j
  simp only [tangentMatrix, LinearMap.toMatrix_apply, Basis.reindex_apply,
    Basis.repr_reindex_apply, Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Change of the indexing set of the defining basis. -/
def columnsInBasis [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)] (K : CompactRealization B)
    (h : Function.Bijective (tangentMatrix d b))
    (hr : ∀ X, tangentMatrix d b ((CoordinateConjugation.complexification B).tangent X) =
      -(tangentMatrix d b X).conjTranspose)
    (hf : ∀ p : G, pointRepresentation d p = 1 → p = 1) : CompactColumnData I := by
  have hb : Function.Bijective (tangentMatrix d (b.reindex e)) := by
    have he : tangentMatrix d (b.reindex e) = (Matrix.reindex e e) ∘ tangentMatrix d b :=
      funext (tangentMatrix_reindex d b e)
    rw [he]
    exact (Matrix.reindex e e).bijective.comp h
  refine { B := B, K := K, V := V, d := d, b := b.reindex e,
           bijective := hb, faithful := hf, real := ?_, torus := ?_ }
  · intro X
    rw [tangentMatrix_reindex, tangentMatrix_reindex, hr]
    ext i j
    rfl
  · intro L _ _ a
    exact doubled_column_torus d (b.reindex e) hb hf a

end ClassicalFPP.CompactFactor
