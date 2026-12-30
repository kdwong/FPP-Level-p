import SharedGK.Modules.Basic
import AlgebraicFPP.CliffordSignEvaluation

/-! A simultaneous scalar action on a one-dimensional inducing space determines
a genuine sign character as soon as the prescribed compact type occurs. -/

noncomputable section
open scoped Classical TensorProduct
open Module
set_option autoImplicit false
set_option maxHeartbeats 540000

namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {X Y W : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

open Representation

variable {H K A M Z : Type} [Group K] [Group H]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup Z] [Module ℂ Z]
    {α : Representation ℂ K A} {μ : Representation ℂ K M} {ρ : Representation ℂ K Z}
    {p : H →* K}

namespace Restriction

theorem signs_of_nonzero_vector (β : Representation ℂ (Signs c) X)
    (v : X) (hv : v ≠ 0) (z : Signs c → ℂ) (hz : ∀ s, β s v = z s • v) :
    ∃ η : Signs c →* ℤˣ, ∀ s, ((η s).val : ℂ) = z s := by
  have he : z 1 = 1 := by
    apply smul_left_injective ℂ hv
    dsimp only
    rw [← hz,map_one,one_smul] <;> rfl
  have hm (s t : Signs c) : z (s * t) = z s * z t := by
    apply smul_left_injective ℂ hv
    dsimp only
    rw [← hz,map_mul,End.mul_apply,hz,map_smul,hz,smul_smul,mul_comm]
  have hs (s : Signs c) : z s * z s = 1 := by
    rw [← hm,show s * s = 1 by simpa only [signs_inv] using mul_inv_cancel s,he]
  have hu (s : Signs c) : ∃ t : ℤˣ, (t.val : ℂ) = z s := by
    rcases mul_self_eq_one_iff.mp (hs s) with hp|hn
    · exact ⟨1,by simp [hp]⟩
    exact ⟨-1,by simp [hn]⟩
  choose e h using hu
  have h₁ : e 1 = 1 := by
    apply Units.ext
    apply (show Function.Injective (fun z : ℤ ↦ (z : ℂ)) from Int.cast_injective)
    dsimp only
    rw [h,he,Units.val_one,Int.cast_one]
  have h₂ (s t) : e (s * t) = e s * e t := by
    apply Units.ext
    rw [Units.val_mul]
    have he' := (h (s*t)).trans (hm s t)
    rw [← h s,← h t] at he'
    apply (show Function.Injective (fun z : ℤ ↦ (z : ℂ)) from Int.cast_injective)
    dsimp only
    rw [Int.cast_mul]
    exact he'
  exact ⟨{ toFun := e, map_one' := h₁, map_mul' := h₂ },h⟩

theorem paired_sign_character (C : Restriction α ρ)
    {B : Representation ℂ H X} (rows : Representation.Equiv (μ.dual.comp p) B)
    (g : Signs c → H) (β : Representation ℂ (Signs c) X)
    (hg : ∀ s, B (g s) = β s)
    (z : Signs c → ℂ) (hz : ∀ s u, C.ev (ρ (p (g s))⁻¹ u) = z s • C.ev u)
    (m : μ.IntertwiningMap ρ) (hm : m ≠ 0) :
    ∃ η : Signs c →* ℤˣ, ∀ s, ((η s).val : ℂ) = z s := by
  obtain ⟨f,hf⟩ := C.fibre_nonzero m hm
  let l := C.fibre m f
  have hn : rows.toLinearEquiv l ≠ 0 :=
    fun h ↦ hf (rows.toLinearEquiv.injective (h.trans (map_zero rows.toLinearEquiv).symm))
  refine signs_of_nonzero_vector β _ hn z ?_
  intro s
  have he : β s (rows.toLinearEquiv l) = rows.toLinearEquiv (l.comp (μ (p (g s))⁻¹)) := by
    rw [← hg]
    exact (rows.toIntertwiningMap.isIntertwining _ _ (g s) l).symm
  rw [he,← map_smul]
  apply congrArg rows.toLinearEquiv
  apply LinearMap.ext
  intro x
  change f (C.ev (m (μ (p (g s))⁻¹ x))) = z s • f (C.ev (m x))
  rw [m.isIntertwining _ _ (p (g s))⁻¹ x,hz,map_smul]

end Restriction
end ClassicalFPP.SectionSeven
