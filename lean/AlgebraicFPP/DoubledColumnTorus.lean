import SharedGK.Modules.Basic
import AlgebraicFPP.CompactColumnData
import AlgebraicFPP.IntegralColumnTorus
import AlgebraicFPP.CommonDiagonalTangent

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

open ABPTV.InvariantDifferentials

/-- Every integral family of diagonal endomorphisms integrates on
the faithful defining representation. -/
theorem primitive_column_torus (h : Function.Bijective (tangentMatrix d b))
    (hf : ∀ p : G, pointRepresentation d p = 1 → p = 1)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (a : I → J → ℤ) :
    ∃ f : (A) →ₐc[ℂ] DiagonalLaurentCoordinate I,
      ∀ i, tangentMatrix d b (coordinateTangentMap f (diagonalLaurentTangent i)) =
        Matrix.diagonal (fun j ↦ (a i j : ℂ)) := by
  letI := d
  have hinj : Function.Injective (lieAction (B := A) V) := by
    intro X Y he
    exact h.injective (congrArg (LinearMap.toMatrix b b) he)
  choose X hX using fun i : I ↦ h.surjective (Matrix.diagonal (fun j ↦ (a i j : ℂ)))
  have hw (i : I) (k : J) :
      ∃ z : ℤ, lieAction V (X i) (b k) = (z : ℂ) • b k := by
    refine ⟨a i k,?_⟩
    apply b.repr.injective
    ext j
    change b.repr (lieAction V (X i) (b k)) j = _
    rw [← LinearMap.toMatrix_apply]
    change tangentMatrix d b (X i) j k = _
    rw [hX, Matrix.diagonal_apply, map_smul, b.repr_self]
    by_cases h : j = k
    · subst j; simp
    · simp [h,Ne.symm h]
  obtain ⟨r,hr⟩ := WeightLattice.torus_of_integral_columns X b hinj hf hw
  exact ⟨r,fun i ↦ (congrArg (tangentMatrix d b) (hr i)).trans (hX i)⟩

/-- The doubling makes the half-turn at every coordinate act trivially
on the defining representation. -/
theorem doubled_column_torus (h : Function.Bijective (tangentMatrix d b))
    (hf : ∀ p : G, pointRepresentation d p = 1 → p = 1)
    {I : Type} [Fintype I] [DecidableEq I] (a : I → J → ℤ) :
    ∃ f : (A) →ₐc[ℂ] DiagonalLaurentCoordinate I,
      (∀ j k : I, (halfTurn j).comp f.toAlgHom = (halfTurn k).comp f.toAlgHom) ∧
      ∀ i, tangentMatrix d b (coordinateTangentMap f (diagonalLaurentTangent i)) =
        (2 : ℂ) • Matrix.diagonal (fun j ↦ (a i j : ℂ)) := by
  let c : I ⊕ Unit → J → ℤ := Sum.elim a (fun _ _ ↦ 0)
  obtain ⟨r,hr⟩ := primitive_column_torus d b h hf c
  refine ⟨doubleDiagonal.comp r,fun j k ↦ AlgHom.ext (fun x ↦
    halfTurn_double_eq j k (r x)),fun i ↦ ?_⟩
  rw [coordinateTangentMap_comp,LieHom.comp_apply,double_tangent,map_add,map_smul]
  have hm (x y : 𝔨) : tangentMatrix d b ((2 : ℂ) • x + y) =
      (2 : ℂ) • tangentMatrix d b x + tangentMatrix d b y := by
    letI := d
    simp only [tangentMatrix,map_smul,map_add]
  rw [hm,hr,hr]
  simp [c]

end ClassicalFPP.CompactFactor
