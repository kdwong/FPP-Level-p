import ClassicalFPP.SectionEightCompactCartan
import ClassicalFPP.CompactBottomCartan

/-! The compact diagonal is already a Cartan subalgebra of the full Lie algebra. -/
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
namespace StarCoordinates
variable (C : StarCoordinates D n)
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} (T : BottomLayerCartan D Q)
local notation "opp" => opposite (n := n)
local notation "color" => side (n := n)

include C T in
/-- The centralizer of the grading with eigenvalues one and minus one
preserves both isotropic summands. In particular the full Cartan is compact. -/
theorem full_fixed (Z : Q.C.h) : complexificationLieEquiv P.theta Z.val = Z.val := by
  apply (cartan_compact_iff_complexTheta_fixed P Z.val).mp
  apply C.compact_of_scalar_bracket
  rw [← T.include_eq]
  have e := LieModule.IsTrivial.trivial (T.includeCompact (C.coords.symm fun _ ↦ 1)) Z
  rw [show ⁅(T.includeCompact (C.coords.symm fun _ ↦ 1)).val,Z.val⁆ = 0 from
    congrArg Subtype.val e]
  exact P.k.zero_mem

include C in
theorem include_project (Z : Q.C.h) : T.includeCompact (T.projectCompact Z) = Z := by
  apply Subtype.ext
  rw [T.include_eq,T.project_eq]
  change (1 / 2 : ℂ) • (Z.val + complexificationLieEquiv P.theta Z.val) = Z.val
  rw [C.full_fixed T,← two_smul ℂ,smul_smul,show (1 / 2 : ℂ) * 2 = 1 by norm_num,one_smul]

include C in
theorem project_include (H : D.h) : T.projectCompact (T.includeCompact H) = H := by
  apply Subtype.ext
  apply Subtype.ext
  rw [← T.include_eq,C.include_project T,T.include_eq]

def fullCoords : Q.C.h ≃ₗ[ℂ] (Fin n → ℂ) :=
  let π : Q.C.h ≃ₗ[ℂ] D.h :=
    { T.projectCompact with
      invFun := T.includeCompact
      left_inv := C.include_project T
      right_inv := C.project_include T }
  π.trans C.coords

def fullBasis : Module.Basis (Fin n) ℂ (Module.Dual ℂ Q.C.h) :=
  (Module.Basis.ofEquivFun (C.fullCoords T)).dualBasis

theorem fullBasis_apply (i : Fin n) (Z : Q.C.h) :
    C.fullBasis T i Z = C.fullCoords T Z i := by
  simp [fullBasis,Module.Basis.ofEquivFun_repr_apply]

theorem fullBasis_include (i : Fin n) (H : D.h) :
    C.fullBasis T i (T.includeCompact H) = C.coords H i := by
  rw [C.fullBasis_apply]
  change C.coords (T.projectCompact _) _ = _
  rw [C.project_include T]

theorem full_diag (Z : Q.C.h) :
    (C.phi Z.val).val = diagonal (diagonalEntries (C.fullCoords T Z)) := by
  have hd := C.diag (T.projectCompact Z)
  rw [← T.include_eq,C.include_project T] at hd
  exact hd

end StarCoordinates
end ClassicalFPP.SectionEight
