import AlgebraicFPP.Symplectic.QuaternionicRowSwapLie
import AlgebraicFPP.QuaternionicBasisMatrices

/-! The diagonal coordinate vectors under interchange of the two rows. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.SectionFour
open scoped TensorProduct Classical Matrix
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.RowSwap

attribute [local instance 100] LieRing.ofAssociativeRing
variable (p q : ℕ)
local notation "I[" p "," q "]" => Fin p ⊕ Fin q
local notation "Idx[" p "," q "]" => (I[p,q]) ⊕ (I[p,q])
local notation "ε[" p "," q "]" => signaturePlaneSign (Fin p) (Fin q)
local notation "E[" p "," q "]" => quaternionicSymplecticComplexification (ε[p,q])
  (signaturePlaneSign_square _ _)
local notation "g[" p "," q "]" => quaternionicSymplecticRealLie (ε[p,q])
local notation "G[" p "," q "]" => ℂ ⊗[ℝ] g[p,q]
local notation "e" => Equiv.sumComm (Fin q) (Fin p)
local notation "σ" => symplecticCoordinateReindex (S := ℂ) (e)

local notation "b[" p "," q "]" => originalQuaternionicCompactCartanBasis p q

theorem axis_diagonal (i : I[p,q]) :
    (E[p,q]) (b[p,q] i).val.val =
      (minusculeDiagonal (Pi.single i (1 : ℂ))).val :=
  CompactWeightData.quaternionic_basis_matrix p q i

theorem axis (i : I[q,p]) :
    lie p q (b[q,p] i).val.val = (b[p,q] ((e) i)).val.val := by
  apply (E[p,q]).injective
  change (E[p,q]) ((E[p,q]).symm
    (symplecticCoordinateLieEquiv (e) ((E[q,p]) (b[q,p] i).val.val))) = (E[p,q]) (b[p,q] ((e) i)).val.val
  rw [LieEquiv.apply_symm_apply,axis_diagonal,axis_diagonal,symplecticCoordinateLieEquiv_diagonal]
  have he : (fun k ↦ (Pi.single i (1 : ℂ) : I[q,p] → ℂ) ((e).symm k)) =
      (Pi.single ((e) i) (1 : ℂ) : I[p,q] → ℂ) := by
    funext k
    obtain ⟨j,rfl⟩ := (e).surjective k
    simp only [Pi.single_apply, Equiv.symm_apply_apply, (e).injective.eq_iff]
  rw [he]

end ClassicalFPP.SectionFive.RowSwap
