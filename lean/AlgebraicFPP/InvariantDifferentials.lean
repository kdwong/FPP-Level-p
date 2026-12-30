import SharedGK.Modules.Basic
import AlgebraicFPP.ConnectedCoordinateDifferential
import ClassicalFPP.SectionTenIntegral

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

open CompactFactor SectionTen Langlands.LinearAlgebraicGroups
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  {j : AlgebraicGroupLieAlgebra ℂ B → AlgebraicGroupLieAlgebra ℂ A}
  {a x : A} {b y : B}

/-- Values at the identity of iterated left-invariant derivatives.
The first entry of the list acts first. -/
def value {ι : Type} (t : ι → AlgebraicGroupLieAlgebra ℂ A) :
    List ι → Module.Dual ℂ A
  | [] => Coalgebra.counit
  | D :: w => (value t w).comp (t D).val.toLinearMap

/-- Equality of all such values along the prescribed tangent map. -/
def Matches (j : AlgebraicGroupLieAlgebra ℂ B → AlgebraicGroupLieAlgebra ℂ A)
    (a : A) (b : B) : Prop :=
  ∀ w, value j w a = value id w b

theorem Matches.residue (h : Matches j a b) :
    Coalgebra.counit (R := ℂ) a = Coalgebra.counit (R := ℂ) b := h []

theorem Matches.derivative (h : Matches j a b) (D : AlgebraicGroupLieAlgebra ℂ B) :
    Matches j ((j D).val a) (D.val b) := fun w ↦ h (D :: w)

theorem matches_zero : Matches j 0 0 := fun w ↦ by rw [map_zero,map_zero]

theorem Matches.add (h : Matches j a b) (k : Matches j x y) :
    Matches j (a+x) (b+y) := fun w ↦ by rw [map_add,map_add,h w,k w]

theorem Matches.sub (h : Matches j a b) (k : Matches j x y) :
    Matches j (a-x) (b-y) := fun w ↦ by rw [map_sub,map_sub,h w,k w]

theorem Matches.smul (h : Matches j a b) (z : ℂ) : Matches j (z • a) (z • b) :=
  fun w ↦ by rw [map_smul,map_smul,h w]

theorem matches_one : Matches j 1 1 := by
  intro w
  cases w with
  | nil =>
    change Bialgebra.counitAlgHom ℂ A 1 = Bialgebra.counitAlgHom ℂ B 1
    rw [map_one,map_one]
  | cons D w =>
    change value j w ((j D).val 1) = value id w (D.val 1)
    rw [Derivation.map_one_eq_zero,Derivation.map_one_eq_zero,map_zero,map_zero]

theorem Matches.mul (h : Matches j a b) (k : Matches j x y) :
    Matches j (a*x) (b*y) := by
  intro w
  induction w generalizing a x b y with
  | nil =>
    change Bialgebra.counitAlgHom ℂ A (a*x) = Bialgebra.counitAlgHom ℂ B (b*y)
    rw [map_mul,map_mul]
    exact congrArg₂ (· * ·) h.residue k.residue
  | cons D w ih =>
    change value j w ((j D).val (a*x)) = value id w (D.val (b*y))
    simp only [Derivation.leibniz,smul_eq_mul,map_add]
    exact congrArg₂ (· + ·) (ih h (k.derivative D)) (ih k (h.derivative D))

variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hb : AlgebraicPointsSeparate B) (hc : ∀ e : B, e*e = e → e = 0 ∨ e = 1)

include hb hc in
theorem eq_zero (h : Matches j 0 b) : b = 0 := by
  let S := {z : B // Matches j 0 z}
  refine zero_of_invariant_derivations hb hc (fun z : S ↦ z.val)
    (fun z ↦ z.property.residue.symm.trans (map_zero _)) ?_ ⟨b,h⟩
  intro D z
  have h' := z.property.derivative D
  rw [map_zero] at h'
  exact ⟨⟨D.val z.val,h'⟩,rfl⟩

include hb hc in
theorem unique (h : Matches j a b) (k : Matches j a y) : b = y := by
  have hk := h.sub k
  rw [sub_self] at hk
  exact sub_eq_zero.mp (eq_zero hb hc hk)

end InvariantDifferentials
end ABPTV
end ClassicalFPP
