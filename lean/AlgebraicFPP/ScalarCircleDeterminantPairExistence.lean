import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCirclePairOfMatrices
import AlgebraicFPP.ScalarCircleClosedInclusion

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle
open Langlands.LinearAlgebraicGroups

open LieAlgebra SectionNine MatrixRealization Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {K J g l : Type} [Group K] [Group J]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {H : HarishChandraPair K g} {Q : HarishChandraPair J l}
  {ρ : Representation ℂ K (Fin n → ℂ)} {τ : Representation ℂ J (Fin n → ℂ)}

variable [FiniteDimensional ℂ g] [IsKilling ℂ g] [NeZero n]
  (M : MatrixRealization g (Fin n)) (L : l ≃ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ)
  (hρ : IsGKModule H ρ (columns M.φ)) (hτ : IsGKModule Q τ (columns L.toLieHom))

include hρ hτ in
/-- For closed matrix groups with the indicated images, the quotient
map, both restriction homomorphisms and the Lie algebra splitting
follow from the defining representations. -/
theorem exists_pair_of_columns
    (hr : ClosedColumns H.group ρ) (ht : ClosedColumns Q.group τ)
    (hh : ∀ X, (∃ k, ρ k = X) ↔ (∃ j, τ j = X) ∧ LinearMap.det X = 1)
    (hs : ∀ t : ℂˣ, ∃ j, τ j = (t : ℂ) • 1) :
    ∃ E : DeterminantPair H Q (Fintype.card (Fin n)),
      (∀ k t, τ (E.q (k,t)) = (t : ℂ) • ρ k) ∧
      (∀ X, E.p X = M.traceProjection (L X)) ∧
      (∀ X, E.d X = traceCharacter (L X)) ∧
      ∀ j, (E.det.det j : ℂ) = LinearMap.det (τ j) := by
  have hi (k) := (hh (ρ k)).mp ⟨k,rfl⟩
  obtain ⟨q,hq⟩ := scalar_extension Q.group ρ τ ht (fun k ↦ (hi k).1) hs
  have he (j) (hj : LinearMap.det (τ j) = 1) : ∃ k, q (k,1) = j := by
    obtain ⟨k,hk⟩ := (hh (τ j)).mpr ⟨⟨j,rfl⟩,hj⟩
    exact ⟨k,ClosedColumns.faithful Q.group τ ht (by rw [hq,Units.val_one,one_smul,hk])⟩
  obtain ⟨r,hr',hi'⟩ := closed_inclusion H.group Q.group ρ τ hr ht q hq
  obtain ⟨s,hs'⟩ := scalar_inclusion Q.group ρ τ ht q hq
  refine ⟨pairOfMatrices M L hρ hτ q hq (fun k ↦ (hi k).2) he r hr' hi' s hs',
    hq,fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩

end ABPTV.ScalarCircle
end ClassicalFPP
