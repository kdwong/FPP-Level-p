import AlgebraicFPP.Symplectic.MatchedFibre
import AlgebraicFPP.Symplectic.FibreCartan
import ClassicalFPP.ParabolicLeviDerivedCharacter
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Multiset.Count

/-! The character on a Levi determines the multiset of coordinates on each factor. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 740000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.PolarRestriction

namespace Fibre.Realization
attribute [local instance] ProperThetaStableParabolic.leviDerived_isKilling
  ProperThetaStableParabolic.leviDerivedCartan_isCartan
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A g}
  {Q : ProperThetaStableParabolic P B}
  {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ} {x : ℝ}
  {n : ℕ} (D : Realization Q.l w) (e : Fin n ≃ {i // w i = x})
  (hd : ∀ H : Q.C.h, (D.matrix (LieSubalgebra.inclusion Q.cartan_le_levi H)).IsDiag)

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "f" => (D.project e).comp (j)
local notation "S" => (D.project e).ker

variable [Nonempty (Fin n)] [Q.ambientPair.Presentation]

include hd in
/-- Equality of the derived infinitesimal characters gives a Weyl
permutation, and equality of the central actions fixes the mean. -/
theorem coordinate_permutation (a : Basis I ℂ Q.C.h)
    (ha : ∀ i, D.matrix ((j) (a i)) = single i i 1)
    (X : Representations.{0} Q.leviPair) (hn : Nontrivial X.V)
    (lam η : Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter X lam)
    (hψ : Q.HasLeviInfinitesimalCharacter X η) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i,
      a.dualBasis.repr lam (e (σ i)).val = a.dualBasis.repr η (e i).val := by
  letI : Nontrivial X.V := hn
  obtain ⟨v,hv⟩ := exists_ne (0 : X.V)
  obtain ⟨hd₁,hz₁⟩ := Q.hasLeviInfinitesimalCharacter_restrictions X lam hχ
  obtain ⟨hd₂,hz₂⟩ := Q.hasLeviInfinitesimalCharacter_restrictions X η hψ
  obtain ⟨σ,hσ⟩ := productMatrixParameterRow_permutation_of_derivedCharacter_and_center
    Q n (D.product e) (D.diagonal (Q := Q) e hd) (D.diagonal_square (Q := Q) e hd)
    lam η (AlgHom.ext fun z ↦ smul_left_injective ℂ hv ((hd₁ z v).symm.trans (hd₂ z v)))
    (smul_left_injective ℂ hv ((hz₁ _ v).symm.trans (hz₂ _ v)))
  refine ⟨σ,fun i ↦ ?_⟩
  simpa only [D.parameter (Q := Q) e hd a ha] using hσ i

end Fibre.Realization
end ClassicalFPP.PolarRestriction
