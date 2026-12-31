import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneZeroRotations
import AlgebraicFPP.PlaneWallOrientations
import AlgebraicFPP.PlanePairedTrial

/-! Lifting all compact generators of the short factor at a wall. -/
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
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

namespace OrthogonalPlanes
open PairedLines Wall
variable {F : SplitMatrices P r J} {R : PairedLines (Fin r × Bool) J} {Θ : Matrix J J ℂ}
  (W : OrthogonalPlanes F R Θ)
local notation "G" => ℂ ⊗[ℝ] g

open Axes PlaneEnd
variable {I : Type} [Fintype I] (e : PairedAxes r I) (odd : I ↪ J)
    (he : ∀ k, odd (e k) = R.v k) (hdis : ∀ k t, R.u k ≠ odd t)
    (E : Fin r → P.k) (K : I → I → P.k)
    (hE : ∀ i, F.L (E i).val = skewUnit (R.u (i,true)) (R.u (i,false)))
    (hK : ∀ a b, a ≠ b → F.L (K a b).val = skewUnit (odd b) (odd a))
    {z : Fin r → ℝ} {i : Fin r}
local notation "M₁" => splitLevi P (F.H z)
local notation "B₁" => rationalStabilizerCoordinate P.adjoint (F.H z)

include he hE hK in
theorem paired_matrix (θ : ℂ) (i : Fin r) :
    F.L (paired e E K θ i).val = θ • R.circle i := by
  change F.L (θ • ((E i).val + (K (e (i,false)) (e (i,true))).val)) = _
  rw [map_smul,map_add,hE,hK _ _ (by simp),he,he,circle]

include W in
theorem lift_zero (X : P.k) (p q : J) (h : z i = 0)
    (hp : R.off i p) (hq : R.off i q) (hm : F.L X.val = skewUnit p q) :
    ∃ t : AlgebraicGroupLieAlgebra ℂ (B₁), ((M₁).inclusion t).val = X.val := by
  have hn := (W.lies z X.val hm).mpr (R.off_zero h hp hq)
  have H : (⟨X.val,hn⟩ : SRV.elementCentralizer (F.H z)) ∈ (M₁).inclusion.range :=
    (W.compact_range z _).mpr ((W.compact X.val).mp X.property)
  obtain ⟨t,ht⟩ := H
  exact ⟨t,congrArg Subtype.val ht⟩

include W hE hK he hdis in
theorem end_rotations (h : z i = 0) :
    ∃ (X : AlgebraicGroupLieAlgebra ℂ (B₁)) (Y : I → I → AlgebraicGroupLieAlgebra ℂ (B₁)),
      ((M₁).inclusion X).val = (E i).val ∧
      ∀ s ∈ endAxes e i, ∀ t ∈ endAxes e i, s ≠ t → ((M₁).inclusion (Y s t)).val = (K s t).val := by
  obtain ⟨X,hX⟩ := W.lift_zero (E i) _ _ h (R.off_even i _) (R.off_even i _) (hE i)
  have hu (s t : I) : ∃ Z : AlgebraicGroupLieAlgebra ℂ (B₁),
      s ∈ endAxes e i → t ∈ endAxes e i → s ≠ t → ((M₁).inclusion Z).val = (K s t).val := by
    by_cases ht : s ∈ endAxes e i ∧ t ∈ endAxes e i ∧ s ≠ t
    · obtain ⟨Z,hZ⟩ := W.lift_zero (K s t) _ _ h
        (R.off_odd e odd he hdis t ht.2.1) (R.off_odd e odd he hdis s ht.1) (hK s t ht.2.2)
      exact ⟨Z,fun _ _ _ ↦ hZ⟩
    exact ⟨0,fun hs h' h'' ↦ (ht ⟨hs,h',h''⟩).elim⟩
  choose Y hY using hu
  exact ⟨X,Y,hX,fun s hs t ht ↦ hY s t hs ht⟩

#print axioms paired_matrix
#print axioms end_rotations
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading
