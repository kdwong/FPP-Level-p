import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCollectFlags

/-! Stabilizers and parabolic projections when no positive exponent is repeated. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A B g : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]


namespace IsFlag
variable [P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
    {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B} {M : GKCoordinates B V} [pM : M.Presentation]
    {N : NormalizedData P.pairCoordinates M} {H : ℂ ⊗[ℝ] g}

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem surjective (R : IsFlag P u H N) : Function.Surjective N.parabolicData.projection := by
  intro X
  have h : X.val ∈ N.parabolicData.parabolic := by
    rw [R.parabolic]
    exact adjointCentralizer_le_nonnegative H (R.centralizer ▸ X.property)
  exact ⟨⟨X.val,h⟩,Subtype.ext (R.fixed _ X.property)⟩

variable {C n : Type} [CommRing C] [HopfAlgebra ℂ C] [LieRing n] [LieAlgebra ℂ n]
  {Q : GKCoordinates C n} [Q.Presentation] {O : NormalizedData P.pairCoordinates Q}
  {I : NormalizedData Q M}

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem inner_surjective (R : IsFlag P u H N) (T : FlagRefinement N O I) :
    Function.Surjective I.parabolicData.projection := by
  intro X
  obtain ⟨Y,rfl⟩ := R.surjective X
  let z := LieSubalgebra.inclusion T.sub Y
  let w : I.parabolicData.parabolic := ⟨O.parabolicData.projection z,(T.fibre z).mpr Y.property⟩
  exact ⟨w,(T.factors Y w rfl).symm⟩

end IsFlag
namespace SplitMatrices
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] (F : SplitMatrices P r J)

local notation "u₀" => rationalStabilizerRestriction P.adjoint

theorem equal_stabilizers (z y : Fin r → ℝ)
    (he : ∀ p q, eigenvalue y p = eigenvalue y q → eigenvalue z p = eigenvalue z q)
    (q : rationalStabilizerCoordinate P.adjoint (F.H y) →ₐc[ℂ]
      rationalStabilizerCoordinate P.adjoint (F.H z))
    (hq : q.comp (u₀ (F.H y)) = u₀ (F.H z)) : Function.Injective q := by
  intro b c h
  obtain ⟨v,rfl⟩ := rationalStabilizerRestriction_surjective P.adjoint (F.H y) b
  obtain ⟨w,rfl⟩ := rationalStabilizerRestriction_surjective P.adjoint (F.H y) c
  have h₀ : v - w ∈ rationalStabilizerIdeal P.adjoint.coact (F.H z) := by
    rw [← rationalStabilizerRestriction_kernel]
    change u₀ (F.H z) (v - w) = 0
    rw [← hq,map_sub]
    exact sub_eq_zero.mpr h
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply stabilizer_separates P _
  intro k
  rw [map_zero]
  have hk := F.fixed (x := y) (y := z) _ (stabilizer_point P (F.H y) k) he
  exact ((rationalStabilizerIdeal_le_ker_iff_atPoint P.adjoint (F.H z) _).mpr hk) h₀

#print axioms equal_stabilizers
#print axioms IsFlag.inner_surjective
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
