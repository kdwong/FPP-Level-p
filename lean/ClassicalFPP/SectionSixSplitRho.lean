import ClassicalFPP.SectionSixCoordinates
import ClassicalFPP.ParabolicRhoTrace

/-! The original nilradical normalization vanishes on split Levi directions. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv P.theta

theorem parabolic_complexTheta_involutive : Function.Involutive θ := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c x =>
    simp only [complexificationLieEquiv_tmul]
    rw [P.isCartan.1 x]

theorem parabolic_complexTheta_grading : θ (Q.grading : 𝔤) = Q.grading := by
  obtain ⟨T, hT⟩ := Q.imaginary_compact
  rw [hT, complexificationLieEquiv_tmul, (mem_fixedLieSubalgebra P.theta _).mp T.property]

theorem parabolic_complexTheta_grading_eigenspace {z : ℂ} {x : 𝔤}
    (hx : x ∈ Q.gradingAction.eigenspace z) : θ x ∈ Q.gradingAction.eigenspace z := by
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅(Q.grading : 𝔤), θ x⁆ = z • θ x
  have h := congrArg θ (Module.End.mem_eigenspace_iff.mp hx)
  change θ ⁅(Q.grading : 𝔤), x⁆ = θ (z • x) at h
  simpa only [LieEquiv.map_lie, parabolic_complexTheta_grading Q, map_smul] using h

theorem parabolic_complexTheta_gradingPart {S : Set ℂ} {x : 𝔤}
    (hx : x ∈ Q.gradingPart S) : θ x ∈ Q.gradingPart S := by
  induction hx using Submodule.iSup_induction' with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | mem z x hx =>
    by_cases hz : z ∈ S
    · have he : x ∈ Q.gradingAction.eigenspace z := by
        simpa only [iSup_pos hz] using hx
      exact Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz
        (parabolic_complexTheta_grading_eigenspace Q he))
    · have he : x = 0 := by simpa only [iSup_neg hz, Submodule.mem_bot] using hx
      rw [he, map_zero]
      exact Submodule.zero_mem _

theorem parabolic_complexTheta_radical {x : 𝔤} (hx : x ∈ Q.u) : θ x ∈ Q.u := by
  change x ∈ Q.u.toSubmodule at hx
  change θ x ∈ Q.u.toSubmodule
  rw [Q.radical_eq_gradingPart] at hx ⊢
  exact parabolic_complexTheta_gradingPart Q hx

theorem parabolic_complexTheta_levi {x : 𝔤} (hx : x ∈ Q.l) : θ x ∈ Q.l := by
  change x ∈ Q.l.toSubmodule at hx
  change θ x ∈ Q.l.toSubmodule
  rw [Q.levi_eq_gradingPart] at hx ⊢
  exact parabolic_complexTheta_gradingPart Q hx

def parabolicRadicalThetaEquiv : Q.u ≃ₗ[ℂ] Q.u where
  toFun x := ⟨θ (x : 𝔤), parabolic_complexTheta_radical Q x.property⟩
  invFun x := ⟨θ (x : 𝔤), parabolic_complexTheta_radical Q x.property⟩
  left_inv x := Subtype.ext (parabolic_complexTheta_involutive (P := P) (x : 𝔤))
  right_inv x := Subtype.ext (parabolic_complexTheta_involutive (P := P) (x : 𝔤))
  map_add' x y := Subtype.ext ((complexificationLieEquiv P.theta).map_add (x : 𝔤) (y : 𝔤))
  map_smul' c x := Subtype.ext ((complexificationLieEquiv P.theta).map_smul c (x : 𝔤))

def parabolicLeviThetaEquiv : Q.l ≃ₗ[ℂ] Q.l where
  toFun x := ⟨θ (x : 𝔤), parabolic_complexTheta_levi Q x.property⟩
  invFun x := ⟨θ (x : 𝔤), parabolic_complexTheta_levi Q x.property⟩
  left_inv x := Subtype.ext (parabolic_complexTheta_involutive (P := P) (x : 𝔤))
  right_inv x := Subtype.ext (parabolic_complexTheta_involutive (P := P) (x : 𝔤))
  map_add' x y := Subtype.ext ((complexificationLieEquiv P.theta).map_add (x : 𝔤) (y : 𝔤))
  map_smul' c x := Subtype.ext ((complexificationLieEquiv P.theta).map_smul c (x : 𝔤))

/-- Invariance of the original Levi half-trace, proved by its actual radical action. -/
theorem parabolic_halfTrace_cartan_invariant (X : Q.l) :
    Q.leviRhoUCharacter (parabolicLeviThetaEquiv Q X) = Q.leviRhoUCharacter X := by
  let E := parabolicRadicalThetaEquiv Q
  let A := Q.radicalAction (LieSubalgebra.inclusion Q.levi_le_parabolic X)
  let Aθ := Q.radicalAction (LieSubalgebra.inclusion Q.levi_le_parabolic
    (parabolicLeviThetaEquiv Q X))
  have hint (v : Q.u) : E (A v) = Aθ (E v) := by
    apply Subtype.ext
    change θ ((Q.radicalAction (LieSubalgebra.inclusion Q.levi_le_parabolic X) v : Q.u) : 𝔤) =
      ((Q.radicalAction (LieSubalgebra.inclusion Q.levi_le_parabolic
        (parabolicLeviThetaEquiv Q X)) (parabolicRadicalThetaEquiv Q v) : Q.u) : 𝔤)
    rw [Q.radical_lie, Q.radical_lie]
    exact (complexificationLieEquiv P.theta).map_lie (X : 𝔤) (v : 𝔤)
  have hc : E.conj A = Aθ := by
    apply LinearMap.ext
    intro v
    change E (A (E.symm v)) = Aθ v
    simpa only [LinearEquiv.apply_symm_apply] using hint (E.symm v)
  have ht := LinearMap.trace_conj' A E
  rw [hc] at ht
  change (1 / 2 : ℂ) * LinearMap.trace ℂ Q.u Aθ = (1 / 2 : ℂ) * LinearMap.trace ℂ Q.u A
  exact congrArg (fun z : ℂ ↦ (1 / 2 : ℂ) * z) ht

theorem parabolic_halfTrace_zero_on_split (X : Q.l)
    (hX : θ (X : 𝔤) = -(X : 𝔤)) : Q.leviRhoUCharacter X = 0 := by
  have hθX : parabolicLeviThetaEquiv Q X = -X := Subtype.ext hX
  have h := parabolic_halfTrace_cartan_invariant Q X
  rw [hθX, map_neg] at h
  have hz : (2 : ℂ) * Q.leviRhoUCharacter X = 0 := by
    simpa only [two_mul] using (eq_neg_iff_add_eq_zero.mp h.symm)
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

/-- The manuscript's original root half-sum, with its existing normalization. -/
theorem parabolic_rhoU_zero_on_split_cartan (X : Q.C.h)
    (hX : θ (X : 𝔤) = -(X : 𝔤)) : Q.rhoU X = 0 := by
  rw [← Q.leviRhoUCharacter_restrict X]
  exact parabolic_halfTrace_zero_on_split Q (LieSubalgebra.inclusion Q.cartan_le_levi X) hX

theorem parabolic_inducing_translation_split_unchanged (lam : Module.Dual ℂ Q.C.h)
    (X : Q.C.h) (hX : θ (X : 𝔤) = -(X : 𝔤)) : (lam - Q.rhoU) X = lam X := by
  change lam X - Q.rhoU X = lam X
  rw [parabolic_rhoU_zero_on_split_cartan Q X hX, sub_zero]

end ClassicalFPP.SectionSix
