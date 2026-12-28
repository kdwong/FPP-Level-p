import ClassicalFPP.RelativePBWInductionFree
import ClassicalFPP.OppositeInducedGrading
import ClassicalFPP.ParabolicInductionComparison
import ClassicalFPP.ParabolicRationalNormalization

noncomputable section

open ClassicalFPP.Representations Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "𝔤" => ℂ ⊗[ℝ] g₀

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized opposite induced module is free over the enveloping
algebra of the compact positive nilradical. Here the compact positive
nilradical is realized as a Lie subalgebra of the positive nilradical. -/
theorem normalizedOppositeInduced_free_over_compactRadical
    (Z : Representations.{max g v} Q.leviPair) :
    let N := P.k.comap Q.u.incl
    let M := Q.oppositeInducedPair (Q.normalizedLevi Z)
    let V := compactLieInducedModule Q.oppositeParabolic (Q.inflateOpposite (Q.normalizedLevi Z)).action
    letI : Module (U (ℂ ⊗[ℝ] g₀)) M.V := (inferInstance : Module (U (ℂ ⊗[ℝ] g₀)) V)
    letI := Module.compHom M.V ((Umap Q.u.incl).comp (Umap N.incl)).toRingHom
    Module.Free (U N) M.V := by
  intro N M V
  exact compactLieInduced_free_of_complement Q.oppositeParabolic Q.u
    Q.isCompl_radical_oppositeParabolic (Q.inflateOpposite (Q.normalizedLevi Z)).action
    (Umap N.incl) (enveloping_free_on_left N)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The adjoint action of the compact positive nilradical on itself has trace
zero, since its invertible grading derivation expresses every adjoint operator
as a commutator. -/
theorem compactRadical_ad_trace_eq_zero :
    let N := P.k.comap Q.u.incl
    ∀ x : N, LinearMap.trace ℂ N (LieAlgebra.ad ℂ N x) = 0 := by
  intro N
  have hT : (Q.grading : 𝔤) ∈ P.k := by
    obtain ⟨T, hT⟩ := Q.imaginary_compact
    change (Q.grading : 𝔤) ∈ P.kReal.toSubmodule.baseChange ℂ
    rw [hT]
    exact Submodule.tmul_mem_baseChange_of_mem Complex.I T.property
  let S : Set ℂ := {z | 0 < z.re}
  have hstab : Q.u.toSubmodule ≤ Q.u.toSubmodule.comap Q.gradingAction := by
    rw [Q.radical_eq_gradingPart]
    change (⨆ z ∈ S, Q.gradingAction.eigenspace z) ≤ (Q.gradingPart S).comap Q.gradingAction
    refine iSup₂_le fun z hz x hx ↦ ?_
    change Q.gradingAction x ∈ Q.gradingPart S
    rw [Module.End.mem_eigenspace_iff.mp hx]
    exact (Q.gradingPart S).smul_mem z (Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz hx))
  let D : Module.End ℂ N :=
    { toFun := fun x ↦ ⟨⟨Q.gradingAction (x.val : 𝔤), hstab x.val.property⟩,
        P.k.lie_mem hT x.property⟩
      map_add' := fun x y ↦ Subtype.ext (Subtype.ext (map_add Q.gradingAction (x.val : 𝔤) y.val))
      map_smul' := fun c x ↦ Subtype.ext (Subtype.ext (map_smul Q.gradingAction c (x.val : 𝔤))) }
  have hD : Function.Surjective D := LinearMap.surjective_of_injective (f := D) (by
    apply (injective_iff_map_eq_zero D).2
    intro x hx
    have hz : Q.gradingAction (x.val : 𝔤) = 0 := congrArg (fun y : N ↦ (y.val : 𝔤)) hx
    have hL : (x.val : 𝔤) ∈ Q.l.toSubmodule := by
      rw [Q.levi_eq_gradingPart]
      refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp) ?_)
      exact Module.End.mem_eigenspace_iff.mpr (by rw [hz, zero_smul])
    have he : (x.val : 𝔤) ∈ Q.u.toSubmodule ⊓ Q.oppositeParabolic.toSubmodule :=
      ⟨x.val.property, (show Q.l.toSubmodule ≤ Q.oppositeParabolic.toSubmodule from le_sup_left) hL⟩
    rw [Q.isCompl_radical_oppositeParabolic.disjoint.eq_bot] at he
    exact Subtype.ext (Subtype.ext ((Submodule.mem_bot ℂ).mp he)))
  intro x
  obtain ⟨y, rfl⟩ := hD x
  have h : LieAlgebra.ad ℂ N (D y) = ⁅D, LieAlgebra.ad ℂ N y⁆ := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    apply Subtype.ext
    change ⁅⁅(Q.grading : 𝔤), (y.val : 𝔤)⁆, (z.val : 𝔤)⁆ =
      ⁅(Q.grading : 𝔤), ⁅(y.val : 𝔤), (z.val : 𝔤)⁆⁆ -
        ⁅(y.val : 𝔤), ⁅(Q.grading : 𝔤), (z.val : 𝔤)⁆⁆
    rw [leibniz_lie, add_sub_cancel_right]
  rw [h, LinearMap.trace_lie]

end ClassicalFPP.ProperThetaStableParabolic
