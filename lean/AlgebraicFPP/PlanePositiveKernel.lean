import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRotationSpectrum

/-! A Levi root changes a double rotation by at most four. Thus an action
ending in the positive strings cannot start on a negative string. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 420000
namespace ClassicalFPP.SectionSeven.PlaneRotation
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ} (l : Fin r → ℕ)
local notation "Idx" => (Fin r → ℤˣ) × (Fin r → ℕ)

theorem positive_before_shift (hl : ∀ i, 2 ≤ l i) (n : Fin r → ℕ)
    (t : Idx) (i : Fin r) {w : ℂ} (hw : w = 0 ∨ w = 4 ∨ w = -4)
    (he : spectrum l t i = spectrum l (1,n) i - w) : t.1 i = 1 := by
  rcases Int.units_eq_one_or (t.1 i) with ha|ha
  · exact ha
  have hh := hl i
  have h : (-4:ℤ) ≤ 2 * stringWeight l t.1 t.2 i - 2 * stringWeight l 1 n i := by
    unfold spectrum at he
    rcases hw with rfl|rfl|rfl
    · have e : 2 * stringWeight l t.1 t.2 i = 2 * stringWeight l 1 n i := by
        rw [sub_zero] at he; exact_mod_cast he
      omega
    · have e : 2 * stringWeight l t.1 t.2 i = 2 * stringWeight l 1 n i - 4 := by exact_mod_cast he
      omega
    have e : 2 * stringWeight l t.1 t.2 i = 2 * stringWeight l 1 n i - -4 := by exact_mod_cast he
    omega
  simp [stringWeight,ha] at h
  omega

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (T : Fin r → End ℂ V) (p : (Fin r → ℤˣ) × (Fin r → ℕ) → V →ₗ[ℂ] W)
    (hl : LocallyFinite T) (hs : ∀ x, (∀ t, p t x = 0) → x = 0)
    (hp : ∀ t i x, p t (T i x) = spectrum l t i • p t x)

include hl hs hp in
theorem positive_kernel_stable (hd : ∀ i, 2 ≤ l i) (D : End ℂ V) (w : Fin r → ℂ)
    (hw : ∀ i, w i = 0 ∨ w i = 4 ∨ w i = -4)
    (hc : ∀ i, ⁅T i,D⁆ = w i • D)
    (v : V) (hv : ∀ m, p (1,m) v = 0) (n : Fin r → ℕ) : p (1,n) (D v) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  let g := (f.comp (p (1,n))).comp D
  have hg : g ∈ joint T (spectrum l (1,n) - w) := by
    intro i x
    have e : T i (D x) - D (T i x) = w i • D x := LinearMap.congr_fun (hc i) x
    have e' : D (T i x) = T i (D x) - w i • D x := by rw [←e,sub_sub_cancel]
    change f (p (1,n) (D (T i x))) = (spectrum l (1,n) i - w i) * f (p (1,n) (D x))
    rw [e',map_sub,map_sub,hp,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_mul]
  apply annihilates T p (spectrum l) hl hs hp hg v
  rintro ⟨a,m⟩ h
  have ha : a = 1 := funext fun i ↦ positive_before_shift l hd n (a,m) i (hw i) (congrFun h i)
  rw [ha,hv]

#print axioms positive_kernel_stable
end ClassicalFPP.SectionSeven.PlaneRotation
