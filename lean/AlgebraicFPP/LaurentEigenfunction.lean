import SharedGK.Modules.Basic
import AlgebraicFPP.LaurentTangentBasis
import AlgebraicFPP.InvariantDifferentialBialgebra

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials


open TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "T" => DiagonalLaurentCoordinate I

open CompactFactor SectionTen Langlands.LinearAlgebraicGroups

variable {A C V : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing C] [HopfAlgebra ℂ C] [AddCommGroup V] [Module ℂ V]
  {j : AlgebraicGroupLieAlgebra ℂ (DiagonalLaurentCoordinate I) →
    AlgebraicGroupLieAlgebra ℂ A}

theorem torus_monomial_action (D : AlgebraicGroupLieAlgebra ℂ T) (m : I → ℤ) :
    D.val (diagonalLaurentMonomial m) =
      (∑ i, (m i : ℂ) * torusCoordinates D i) • diagonalLaurentMonomial m := by
  have he : LinearMap.tensorComponent (tangentFunctional T D)
      (Coalgebra.comul (diagonalLaurentMonomial m)) = D.val (diagonalLaurentMonomial m) :=
    congrArg (fun E : Derivation ℂ T T ↦ E (diagonalLaurentMonomial m))
      (extend_evaluateDerivationAtIdentity ℂ T D.val D.property)
  rw [← he, (AddMonoidAlgebra.isGroupLikeElem_single_one
    (R := ℂ) (A := ℂ) m).comul_eq_tmul_self,LinearMap.tensorComponent_tmul,
    torus_monomial_derivative]

/-- An integral simultaneous eigenfunction has the same derivatives
at the identity as the Laurent monomial with that exponent and residue. -/
theorem eigenfunction_laurent (x : A) (m : I → ℤ)
    (h : ∀ D, (j D).val x = (∑ i, (m i : ℂ) * torusCoordinates D i) • x) :
    Matches j x (Coalgebra.counit (R := ℂ) x • diagonalLaurentMonomial m) := by
  intro w
  induction w with
  | nil =>
    change Coalgebra.counit x = Coalgebra.counit (R := ℂ) _
    simp [diagonalLaurentMonomial,AddMonoidAlgebra.counit_single]
  | cons D w ih =>
    change value j w ((j D).val x) =
      value id w (D.val (Coalgebra.counit (R := ℂ) x • diagonalLaurentMonomial m))
    have hD : D.val (Coalgebra.counit (R := ℂ) x • diagonalLaurentMonomial m) =
        Coalgebra.counit (R := ℂ) x • D.val (diagonalLaurentMonomial m) :=
      D.val.toLinearMap.map_smul _ _
    rw [h,hD,torus_monomial_action,smul_comm (Coalgebra.counit (R := ℂ) x),
      map_smul, map_smul, ih]

theorem matching_of_integral_span (f : V →ₗ[ℂ] A)
    (hs : Submodule.span ℂ {v : V | ∃ m : I → ℤ,
      ∀ D, (j D).val (f v) = (∑ i, (m i : ℂ) * torusCoordinates D i) • f v} = ⊤)
    (v : V) : ∃ y, Matches j (f v) y := by
  have hv : v ∈ Submodule.span ℂ {v : V | ∃ m : I → ℤ,
      ∀ D, (j D).val (f v) = (∑ i, (m i : ℂ) * torusCoordinates D i) • f v} := by
    rw [hs]
    trivial
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m,h⟩ := hx
    exact ⟨_,eigenfunction_laurent _ m h⟩
  | zero => rw [map_zero]; exact ⟨_,matches_zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    rw [map_add]
    exact ⟨_,ha.add hb⟩
  | smul z v _ hv =>
    obtain ⟨a,ha⟩ := hv
    rw [map_smul]
    exact ⟨_,ha.smul z⟩

end InvariantDifferentials
end ABPTV
end ClassicalFPP
