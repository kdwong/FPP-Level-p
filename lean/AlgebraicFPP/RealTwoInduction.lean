import SharedGK.Modules.Basic
import AlgebraicFPP.LeftRealization
import AlgebraicFPP.GeneralLinearFirstLevel

/-! For a discrete plane the compact degree is k and the angular
character in Vogan's convention has degree k−1. In the unshifted
normalization of §2 the inducing character has degree k−2. -/

noncomputable section
open scoped Classical TensorProduct ComplexConjugate
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra ClassicalLinearRealGroup SectionNine

open Matrix SectionSix SectionNine.TypeBD Rows TypeC TypeBD.Matrices

namespace RealTwo

variable {g A : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing A] [HopfAlgebra ℝ A]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {P : CartanPair A g}
  {L : Type} [CommRing L] [HopfAlgebra ℂ L]

omit [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] in
/-- On a one-root radical the half-sum takes value one on the coroot. -/
theorem half_sum (Q : ProperThetaStableParabolic P L) (hu : Subsingleton Q.RadicalRoot)
    (β : Q.RadicalRoot) : Q.rhoU (Q.C.rootSystem.coroot β.val) = 1 := by
  have h : Finset.univ.filter (fun α : Q.C.h.root ↦ 0 < (α.val Q.grading).re) =
      {β.val} := by
    ext α
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun hα ↦ congrArg Subtype.val (hu.elim ⟨α,hα⟩ β), fun he ↦ he.symm ▸ β.property⟩
  rw [ProperThetaStableParabolic.rhoU,h,Finset.sum_singleton,LinearMap.smul_apply,
    show Q.C.rootSystem.root β.val (Q.C.rootSystem.coroot β.val) = 2 from
      Q.C.rootSystem.root_coroot_two β.val,smul_eq_mul]
  norm_num

variable (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) (X : HC.{0} (ambient P ha))

/-- The compact-Cartan alternative in Vogan, (5.18)–(5.20) and
Theorems 6.18(b), 6.19(b), for the group modulo positive scalars.
The character of the one-dimensional Levi is given before the shift. -/
def PlaneInduction (k : ℕ) : Prop :=
  ∃ (L : Type) (_ : CommRing L) (_ : HopfAlgebra ℂ L)
    (Q : ProperThetaStableParabolic P L) (hb : IsLinearlyReductive.{0} L),
    letI := restrictedPresentation Q hb
    ∃ (Z : HC.{0} (levi Q hb)) (ξ : Module.Dual ℂ Q.C.h),
      Simple Z ∧ Module.finrank ℂ Z.obj.V = 1 ∧ Q.HasLeviInfinitesimalCharacter Z.obj ξ ∧
      Q.degree = 0 ∧ Subsingleton Q.RadicalRoot ∧
      (∀ β : Q.RadicalRoot, ξ (Q.C.rootSystem.coroot β.val) = (k : ℂ) - 2) ∧
      Simple ((leftInduction Q ha hb Q.degree).obj Z.obj) ∧
      X.obj.IsSubquotient ((leftInduction Q ha hb Q.degree).obj Z.obj)

/-- A discrete plane of circle degree at least two gives an actual
proper realization in the strictly good range. -/
theorem proper_of_plane {k : ℕ} (hk : 2 ≤ k) (hX : Simple X) (h : PlaneInduction ha X k) :
    HasProperLeftWeaklyGood ha X := by
  obtain ⟨L,hr,hh,Q,hb,Z,ξ,hZ,_,hχ,_,hu,hξ,hi,hsub⟩ := h
  let _ := restrictedPresentation Q hb
  have : Simple X.obj := (HC.simple_iff X).mp hX
  refine ⟨L,hr,hh,Q,hb,Z,ξ,hZ,hχ,?_,hsub.nonempty_iso⟩
  intro β
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  apply le_of_lt
  rw [ProperThetaStableParabolic.shiftedPairing, LinearMap.add_apply,hξ,half_sum Q hu]
  norm_num [Complex.add_re,Complex.sub_re]
  linarith

end RealTwo
end ClassicalFPP.ABPTV
