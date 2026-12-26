import ClassicalFPP.SectionFiveQuaternionicChamberLemmas

/-! Equivariant evaluation on the defining factor of the first end wall. -/

noncomputable section
open LieAlgebra LieModule
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

def symplecticDefiningHomSpace {m : ℕ} {T : Type} [AddCommGroup T] [Module ℂ T]
    (P : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T) :
    Submodule ℂ ((Fin (m + 1) ⊕ Fin (m + 1) → ℂ) →ₗ[ℂ] T) := by
  exact
    { carrier := {f | ∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) v,
        f (X.val.mulVec v) = P X (f v)}
      zero_mem' := by intro X v; simp only [LinearMap.zero_apply, map_zero]
      add_mem' := by
        intro f g hf hg X v
        simp only [LinearMap.add_apply, hf X v, hg X v, map_add]
      smul_mem' := by
        intro c f hf X v
        exact (congrArg (fun y ↦ c • y) (hf X v)).trans ((P X).map_smul c (f v)).symm }
def symplecticDefiningHomAction {m : ℕ} {T : Type} [AddCommGroup T] [Module ℂ T]
    (P : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T)
    (Q : LieAlgebra.Symplectic.sp (Fin 1) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T)
    (hcomm : ∀ X Y, Commute (P X) (Q Y)) :
    LieAlgebra.Symplectic.sp (Fin 1) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (symplecticDefiningHomSpace P) := by
  let post (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ)
      (f : symplecticDefiningHomSpace P) : symplecticDefiningHomSpace P :=
    ⟨(Q Y).comp f.val, by
      intro X v
      change Q Y (f.val (X.val.mulVec v)) = P X (Q Y (f.val v))
      rw [f.property X v]
      exact (LinearMap.congr_fun (hcomm X Y).eq (f.val v)).symm⟩
  refine
    { toFun := fun Y ↦
        { toFun := post Y
          map_add' := by
            intro f g
            apply Subtype.ext
            apply LinearMap.ext
            intro v
            change Q Y (f.val v + g.val v) = Q Y (f.val v) + Q Y (g.val v)
            exact (Q Y).map_add _ _
          map_smul' := by
            intro c f
            apply Subtype.ext
            apply LinearMap.ext
            intro v
            change Q Y (c • f.val v) = c • Q Y (f.val v)
            exact (Q Y).map_smul c _ }
      map_add' := ?_
      map_smul' := ?_
      map_lie' := ?_ }
  · intro Y Z
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change Q (Y + Z) (f.val v) = Q Y (f.val v) + Q Z (f.val v)
    rw [map_add, LinearMap.add_apply]
  · intro c Y
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change Q (c • Y) (f.val v) = c • Q Y (f.val v)
    rw [map_smul, LinearMap.smul_apply]
  · intro Y Z
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change Q ⁅Y, Z⁆ (f.val v) =
      Q Y (Q Z (f.val v)) - Q Z (Q Y (f.val v))
    exact LinearMap.congr_fun (Q.map_lie Y Z) (f.val v)

section

variable {m : ℕ} {T : Type} [AddCommGroup T] [Module ℂ T]
variable {P : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T}
variable {Q : LieAlgebra.Symplectic.sp (Fin 1) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T}

/-- The evaluation map intertwines the action on the defining factor. -/
theorem symplecticDefiningHom_evaluation_left
    (hcomm : ∀ X Y, Commute (P X) (Q Y)) (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) :
    let H := symplecticDefiningHomSpace P
    let d := symplecticDefiningHomAction P Q hcomm
    letI := LieRingModule.compLieHom H d
    letI := LieModule.compLieHom H d
    ∀ (M : LieSubmodule ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ) H)
      (w : (Fin (m + 1) ⊕ Fin (m + 1) → ℂ) ⊗[ℂ] M),
      let E := tensorEvaluation ((symplecticDefiningHomSpace P).subtype.comp M.incl.toLinearMap)
      E (TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id w) = P X (E w) := by
  intro H d M w
  exact tensorEvaluation_map_left _ _ _ (fun v u ↦ u.val.property X v) w

/-- The evaluation map intertwines the action on the rank-one factor. -/
theorem symplecticDefiningHom_evaluation_right
    (hcomm : ∀ X Y, Commute (P X) (Q Y)) (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
    let H := symplecticDefiningHomSpace P
    let d := symplecticDefiningHomAction P Q hcomm
    letI := LieRingModule.compLieHom H d
    letI := LieModule.compLieHom H d
    ∀ (M : LieSubmodule ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ) H)
      (w : (Fin (m + 1) ⊕ Fin (m + 1) → ℂ) ⊗[ℂ] M),
      let E := tensorEvaluation ((symplecticDefiningHomSpace P).subtype.comp M.incl.toLinearMap)
      E (TensorProduct.map LinearMap.id (LieModule.toEnd ℂ _ M Y) w) = Q Y (E w) := by
  intro H d M w
  exact tensorEvaluation_map_right _ _ _ (fun _ _ ↦ rfl) w

end

end ClassicalFPP.SectionFive
