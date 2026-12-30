import ClassicalFPP.PairedRowCoordinates
import ClassicalFPP.SectionEightDiagonalRoots

/-! The type D roots in the full diagonal Cartan, whether or not a
proper parabolic has been chosen. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionSeven
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {n : ℕ}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Fin n ⊕ Fin n
variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "opp" => opposite (n := n)

theorem StarCoordinates.diagonal_range (C : StarCoordinates D n)
    (G : PositiveCartan 𝔤) (b : Module.Basis (Fin n) ℂ (Module.Dual ℂ G.h))
    (hd : ∀ Z : G.h, (C.phi.toLieHom Z.val).val =
      Matrix.diagonal (fun i : J ↦ Sum.elim (⇑b) (-⇑b) i Z)) :
    Set.range G.rootSystem.root = compactRowCoordinateRoots (Fin 0) b := by
  let w : J → Module.Dual ℂ G.h := Sum.elim b (-⇑b)
  have hr := range_root_of_paired_matrix_equiv G.h (opp) opposite_twice
    C.phi w hd
  let f : J ≃ CompactRowIndex (Fin 0) (Fin n) :=
    { toFun := Sum.inr
      invFun := Sum.elim Fin.elim0 id
      left_inv := fun _ ↦ rfl
      right_inv := by rintro (i|i); exact Fin.elim0 i; rfl }
  have he := pairedWeightDifferences_reindex (opp) (compactRowOpposite (Fin 0) (Fin n))
    f (by rintro (i|i) <;> rfl) w (compactRowCartanWeight b)
    (by rintro (i|i) <;> rfl)
  rw [← compactRow_matrix_root_differences]
  exact hr.trans he

namespace DiagonalChamber

variable {C : StarCoordinates D n} {x : Fin n → ℝ} (T : DiagonalChamber C x)

def basis : Module.Basis (Fin n) ℂ (Module.Dual ℂ T.cartan.h) :=
  (Module.Basis.ofEquivFun (T.embed.symm.toLinearEquiv.trans C.coords)).dualBasis

theorem basis_apply (i : Fin n) (Z : T.cartan.h) :
    T.basis i Z = C.basis i (T.embed.symm Z) := by
  simp [basis,Module.Basis.ofEquivFun_repr_apply,C.basis_apply]

theorem root_range :
    Set.range T.cartan.rootSystem.root = compactRowCoordinateRoots (Fin 0) T.basis := by
  apply C.diagonal_range
  intro Z
  rw [T.diagonal]
  apply congrArg Matrix.diagonal
  funext i
  cases i <;> simp [weights,StarCoordinates.weights,basis_apply]

end DiagonalChamber
end ClassicalFPP.SectionEight
