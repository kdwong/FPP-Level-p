import SharedGK.Modules.Basic
import AlgebraicFPP.LinearGraphRealization
import AlgebraicFPP.GeneratedTorus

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
open SectionNine LieAlgebra
open ABPTV

variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {J V : Type} [Fintype J] [DecidableEq J] [Nonempty J] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (P : CartanPair A g) (M : MatrixRealization (ℂ ⊗[ℝ] g) J)
  (b : Basis J ℂ V)


open ABPTV.InvariantDifferentials

/-- Passage from a compact graph to its projection, retaining lifts
of all one-parameter subgroups in the prescribed Lie algebra. -/
theorem linear_torus_projection {W T : Type} [CommRing T] [HopfAlgebra ℝ T]
    [CommRing W] [HopfAlgebra ℝ W]
    (hT : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] T)) (K : CompactRealization T)
    (hc : ∀ x : ℂ ⊗[ℝ] T, x*x = x → x = 0 ∨ x = 1)
    (d' : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] T) V)
    (π : (ℂ ⊗[ℝ] A) →ₐc[ℂ] (ℂ ⊗[ℝ] W))
    (q : (ℂ ⊗[ℝ] W) →ₐc[ℂ] (ℂ ⊗[ℝ] T))
    (U : Submodule ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] W)))
    (h : ∃ p : Inflation A T, p.pullℂ = q.comp π ∧
      ∀ X, tangentMatrix d' b X = M.φ ((p.upstairs P).inclusion X))
    (ht : ∀ {I : Type} [Fintype I] [DecidableEq I]
        (s : (ℂ ⊗[ℝ] W) →ₐc[ℂ] DiagonalLaurentCoordinate I),
        (∀ j, coordinateTangentMap s (diagonalLaurentTangent j) ∈ U) →
        ∃ u : (ℂ ⊗[ℝ] T) →ₐc[ℂ] DiagonalLaurentCoordinate I, u.comp q = s) :
    ∃ (A' : Type) (_ : CommRing A') (_ : HopfAlgebra ℝ A')
      (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')) (_ : CompactRealization A')
      (p : Inflation A A') (d' : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A') V),
      (∀ x : ℂ ⊗[ℝ] A', x*x = x → x = 0 ∨ x = 1) ∧
      (∀ X, tangentMatrix d' b X = M.φ ((p.upstairs P).inclusion X)) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (s : (ℂ ⊗[ℝ] W) →ₐc[ℂ] DiagonalLaurentCoordinate I),
        (∀ j, coordinateTangentMap s (diagonalLaurentTangent j) ∈ U) →
        ∃ u : (ℂ ⊗[ℝ] A') →ₐc[ℂ] DiagonalLaurentCoordinate I,
          u.comp p.pullℂ = s.comp π := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨T,_,_,hT,K,p,d',hc,he,?_⟩
  intro I _ _ s hs
  obtain ⟨u,hu⟩ := ht s hs
  refine ⟨u,?_⟩
  rw [hp, ← hu]
  rfl

end ClassicalFPP.CompactFactor
