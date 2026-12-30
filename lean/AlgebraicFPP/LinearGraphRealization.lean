import SharedGK.Modules.Basic
import AlgebraicFPP.LinearTangentTransport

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

/-- A compact connected graph whose two projections have the prescribed
differential yields an integrating representation of the covering. -/
theorem linear_graph_realization {T : Type} [CommRing T] [HopfAlgebra ℝ T]
    (hT : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] T)) (K : CompactRealization T)
    (hc : ∀ x : ℂ ⊗[ℝ] T, x*x = x → x = 0 ∨ x = 1)
    (d' : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] T) V)
    (r : (ℂ ⊗[ℝ] A) →ₐc[ℂ] (ℂ ⊗[ℝ] T))
    (h : ∃ p : Inflation A T, p.pullℂ = r ∧
      ∀ X, tangentMatrix d' b X = M.φ ((p.upstairs P).inclusion X)) :
    ∃ (A' : Type) (_ : CommRing A') (_ : HopfAlgebra ℝ A')
      (_ : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A')) (_ : CompactRealization A')
      (p : Inflation A A') (d' : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A') V),
      (∀ x : ℂ ⊗[ℝ] A', x*x = x → x = 0 ∨ x = 1) ∧
      ∀ X, tangentMatrix d' b X = M.φ ((p.upstairs P).inclusion X) := by
  obtain ⟨p,_,he⟩ := h
  exact ⟨T,_,_,hT,K,p,d',hc,he⟩

end ClassicalFPP.CompactFactor
