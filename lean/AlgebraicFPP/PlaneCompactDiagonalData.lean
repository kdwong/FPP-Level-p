import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDiagonalQuotient

/-! The positive determinant section and the residual quotient. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups WithConv
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 380000
set_option maxRecDepth 2600

namespace ClassicalFPP.SectionSeven.ParityTensor
open RationalComodule
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
local notation "G" D:arg => WithConv (D →ₐ[ℂ] ℂ)

local notation "pt" f:arg => pointPullback (F := ℂ) f

structure CompactDiagonal (A B : Type) [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    (ψ : (G A) →* ℤˣ) (p : (G B) →* (G A)) where
  I : Type
  [grp : Group I]
  q : (G B) →* I
  θ : I →* ℤˣ
  same : ∀ j, ψ (p j) = θ (q j)
  trivial : ∀ j, p j = 1 → q j = 1 → j = 1
  onto : ∀ h b, ψ h = θ b → ∃ j, p j = h ∧ q j = b
  C : Type
  [ring : CommRing C]
  [hopf : HopfAlgebra ℂ C]
  w : A →ₐc[ℂ] C
  surj : Function.Surjective w
  points : AlgebraicPointsSeparate C
  red : IsLinearlyReductive.{0} C
  b : B →ₐc[ℂ] C
  ker : ∀ h : G A, (∃ z : C →ₐ[ℂ] ℂ, z.comp w.toAlgHom = h.ofConv) ↔ ψ h = 1
  sect : ∀ z, p ((pt b) z) = (pt w) z ∧ q ((pt b) z) = 1

attribute [instance] CompactDiagonal.grp CompactDiagonal.ring CompactDiagonal.hopf

variable {ψ : WithConv (A →ₐ[ℂ] ℂ) →* ℤˣ}
    {p : WithConv (B →ₐ[ℂ] ℂ) →* WithConv (A →ₐ[ℂ] ℂ)}
    (R : CompactDiagonal A B ψ p)

theorem CompactDiagonal.split :
    ∃ d : (G A) → G B, (∀ h, ψ h = 1 → p (d h) = h ∧ R.q (d h) = 1) ∧
      (∀ h, ψ h = 1 → ∃ z : R.C →ₐ[ℂ] ℂ,
        z.comp R.w.toAlgHom = h.ofConv ∧ z.comp R.b.toAlgHom = (d h).ofConv) := by
  classical
  have hk (h : G A) : ∃ t : G B, ψ h = 1 → (p t = h ∧ R.q t = 1) ∧
      ∃ z : R.C →ₐ[ℂ] ℂ, z.comp R.w.toAlgHom = h.ofConv ∧ z.comp R.b.toAlgHom = t.ofConv := by
    by_cases hp : ψ h = 1
    · obtain ⟨z,hz⟩ := (R.ker h).mpr hp
      obtain ⟨he,hq⟩ := R.sect (toConv z)
      exact ⟨_,fun _ ↦ ⟨⟨he.trans (WithConv.ext hz),hq⟩,z,hz,rfl⟩⟩
    exact ⟨1,fun a ↦ False.elim (hp a)⟩
  choose d hd using hk
  exact ⟨d,fun h e ↦ (hd h e).1,fun h e ↦ (hd h e).2⟩

#print axioms CompactDiagonal.split
end ClassicalFPP.SectionSeven.ParityTensor
