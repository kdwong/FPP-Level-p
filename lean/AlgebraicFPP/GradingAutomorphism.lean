import ClassicalFPP.ParabolicConjugation
import ClassicalFPP.ParabolicRhoTrace

/-! A Lie automorphism fixing the grading preserves the Levi,
the nilradical and its trace character. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxRecDepth 3100
set_option maxHeartbeats 760000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ProperThetaStableParabolic
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g V : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [AddCommGroup V] [Module ℂ V]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A g}
  (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "U" => UniversalEnvelopingAlgebra ℂ

variable (f : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g))
variable (hf : f Q.grading.val = Q.grading.val)

include hf in
theorem map_gradingPart (S : Set ℂ) :
    Q.gradingPart S ≤ (Q.gradingPart S).comap f.toLinearEquiv.toLinearMap := by
  unfold gradingPart
  refine iSup₂_le fun z hz ↦ ?_
  intro x hx
  change f x ∈ Q.gradingPart S
  apply Submodule.mem_iSup_of_mem z
  apply Submodule.mem_iSup_of_mem hz
  have he : ⁅Q.grading.val,x⁆ = z • x := Module.End.mem_eigenspace_iff.mp hx
  refine Module.End.mem_eigenspace_iff.mpr ?_
  change ⁅Q.grading.val,f x⁆ = z • f x
  rw [← hf,← f.map_lie,he,map_smul]

include hf in
theorem map_subalgebra_of_grading (S : Set ℂ) (M : LieSubalgebra ℂ 𝔤)
    (hm : M.toSubmodule = Q.gradingPart S) : M.map f.toLieHom = M := by
  have hf' : f.symm Q.grading.val = Q.grading.val :=
    f.injective ((f.apply_symm_apply _).trans hf.symm)
  ext x
  rw [LieSubalgebra.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    have h : y ∈ Q.gradingPart S := hm ▸ (show y ∈ M.toSubmodule from hy)
    exact show f y ∈ M.toSubmodule from hm.symm ▸ (show f y ∈ Q.gradingPart S from
      Q.map_gradingPart f hf S h)
  intro hx
  have h : x ∈ Q.gradingPart S := hm ▸ (show x ∈ M.toSubmodule from hx)
  refine ⟨f.symm x,?_,f.apply_symm_apply _⟩
  exact show f.symm x ∈ M.toSubmodule from hm.symm ▸ (show f.symm x ∈ Q.gradingPart S from
    Q.map_gradingPart f.symm hf' S h)

include hf in
theorem map_levi_of_grading : Q.l.map f.toLieHom = Q.l :=
  Q.map_subalgebra_of_grading f hf _ _ Q.levi_eq_gradingPart

include hf in
theorem map_radical_of_grading : Q.u.map f.toLieHom = Q.u :=
  Q.map_subalgebra_of_grading f hf _ _ Q.radical_eq_gradingPart

def onLevi (f : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) (hf : f Q.grading.val = Q.grading.val) :
    Q.l ≃ₗ⁅ℂ⁆ Q.l :=
  f.ofSubalgebras Q.l Q.l (Q.map_levi_of_grading f hf)

theorem onLevi_coe (x : Q.l) : (Q.onLevi f hf x).val = f x.val := rfl

/-- The half trace of the action on the nilradical is invariant. -/
theorem leviRhoUCharacter_onLevi (X : Q.l) :
    Q.leviRhoUCharacter (Q.onLevi f hf X) = Q.leviRhoUCharacter X := by
  let e := (f.ofSubalgebras Q.u Q.u (Q.map_radical_of_grading f hf)).toLinearEquiv
  let r (Y : Q.l) := Q.radicalAction (LieSubalgebra.inclusion Q.levi_le_parabolic Y)
  have he : r (Q.onLevi f hf X) = e.conj (r X) := by
    apply LinearMap.ext
    intro w
    obtain ⟨z,rfl⟩ := e.surjective w
    change r (Q.onLevi f hf X) (e z) = e (r X (e.symm (e z)))
    rw [e.symm_apply_apply]
    apply Subtype.ext
    have hr (A : Q.l) (y : Q.u) : (r A y).val = ⁅A.val,y.val⁆ :=
      Q.radical_lie _ _
    have he' (y : Q.u) : (e y).val = f y.val := rfl
    rw [hr,Q.onLevi_coe,he',he',hr,LieEquiv.map_lie]
  change (1 / 2 : ℂ) * LinearMap.trace ℂ Q.u (r (Q.onLevi f hf X)) =
    (1 / 2 : ℂ) * LinearMap.trace ℂ Q.u (r X)
  rw [he,LinearMap.trace_conj']

end ClassicalFPP.ProperThetaStableParabolic
