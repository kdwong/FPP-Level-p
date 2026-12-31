import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneGradingBlocks
import AlgebraicFPP.PlaneInnerParabolic
import AlgebraicFPP.PlaneSplitMatrices

/-! The fine projections coincide on the intersection of two ordinary parabolics. -/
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

namespace SplitMatrices
variable (F : SplitMatrices P r J)

local notation "G" => ℂ ⊗[ℝ] g

variable [P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
    {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
    {M : GKCoordinates B V} [pM : M.Presentation]
    {a d : Grade r} {N N' : NormalizedData P.pairCoordinates M}
    (R : IsFlag P u (F.H a.val) N) (S : IsFlag P u (F.H d.val) N')

include R S in
theorem projection_eq (x : N.parabolicData.parabolic) (y : N'.parabolicData.parabolic)
    (hx : x.val = y.val) :
    N.parabolicData.projection x = N'.parabolicData.projection y := by
  let A := N.parabolicData.projection x
  let D := N'.parabolicData.projection y
  have hD : ⁅F.H d.val,D.val⁆ = 0 :=
    (congrArg (fun U : LieSubalgebra ℂ (G) ↦ D.val ∈ U) S.centralizer).mp D.property
  have hA : ⁅F.H a.val,A.val⁆ = 0 :=
    (congrArg (fun U : LieSubalgebra ℂ (G) ↦ A.val ∈ U) R.centralizer).mp A.property
  apply Subtype.ext
  change A.val = D.val
  apply F.faithful
  apply F.R.ext_block
  intro i j
  by_cases e : i = j
  · subst j
    have ha := (F.axes a.val).positive_entry (R.difference x) (i := i) (j := i) le_rfl
    have hd := (F.axes d.val).positive_entry (S.difference y) (i := i) (j := i) le_rfl
    rw [map_sub,map_sub,sub_eq_zero,hx] at ha
    rw [map_sub,map_sub,sub_eq_zero] at hd
    exact ha.symm.trans hd
  exact (((F.axes a.val).centralizes_iff F.faithful (grade_injective a) A.val).mp hA i j e).trans
    (((F.axes d.val).centralizes_iff F.faithful (grade_injective d) D.val).mp hD i j e).symm

variable {C : Type} [CommRing C] [HopfAlgebra ℂ C] {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
    {Q : GKCoordinates C W} [pQ : Q.Presentation] {z : Fin r → ℝ}

include R in
theorem inside_iff (c : W = SRV.elementCentralizer (F.H z)) (t : W) :
    t.val ∈ N.parabolicData.parabolic ↔
      ∀ i j, eigenvalue z i = eigenvalue z j → eigenvalue a.val i < eigenvalue a.val j →
        F.R.block i j (F.L t.val) = 0 := by
  rw [R.parabolic,(F.axes a.val).mem_iff F.faithful]
  refine ⟨fun h i j _ e ↦ h i j e,fun h i j e ↦ ?_⟩
  by_cases he : eigenvalue z i = eigenvalue z j
  · exact h i j he e
  have ht : ⁅F.H z,t.val⁆ = 0 :=
    (congrArg (fun U : LieSubalgebra ℂ (G) ↦ t.val ∈ U) c).mp t.property
  exact (F.axes z).eigen_block (c := 0)
    (by rw [← F.L.map_lie,ht,map_zero,Complex.ofReal_zero,zero_smul]) i j (sub_ne_zero.mpr he)

include R S in
theorem same_inner (c : W = SRV.elementCentralizer (F.H z))
    (ht : ∀ i j, eigenvalue z i = eigenvalue z j →
      (eigenvalue d.val i < eigenvalue d.val j ↔ eigenvalue a.val i < eigenvalue a.val j))
    {f : C →ₐc[ℂ] B} {I : NormalizedData Q M}
    (hi : InnerFlag.Compatible N f I.parabolicData) :
    InnerFlag.Compatible N' f I.parabolicData := by
  have hm (t : W) : t.val ∈ N.parabolicData.parabolic ↔ t.val ∈ N'.parabolicData.parabolic := by
    rw [F.inside_iff R c t,F.inside_iff S c t]
    exact ⟨fun h i j e l ↦ h i j e ((ht i j e).mp l),
      fun h i j e l ↦ h i j e ((ht i j e).mpr l)⟩
  refine ⟨hi.parabolic.trans (by apply SetLike.ext; exact hm),?_,hi.compact⟩
  intro x y e
  let t : N.parabolicData.parabolic := ⟨x.val.val,
    (congrArg (fun U : LieSubalgebra ℂ W ↦ x.val ∈ U) hi.parabolic).mp x.property⟩
  exact (hi.projection x t rfl).trans (F.projection_eq R S t y e)

#print axioms same_inner
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
