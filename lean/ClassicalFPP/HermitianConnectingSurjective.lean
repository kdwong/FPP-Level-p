import ClassicalFPP.HermitianNativeExtConnecting
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Abelian Opposite WithConv
open ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

set_option allowUnsafeReducibility true in
attribute [local irreducible] projectiveHomologyIsoExt

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  [HasExt.{u} (Representations.{u} P)] (X : Representations.{u} P) (R : ProjectiveResolution X)
  (S : ShortComplex (Representations.{u} P)) (hS : S.ShortExact) [Projective S.X₂]

local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "hD" => restrictedHermitianDual_shortExact γ hB hP l hl h₁ S hS
local notation "hA" => projectiveHomCochainFunctor_map_shortExact ℤ R.complex R.projective
  (S.op.map (D)) (hD)
local notation "p" => projectiveHomologyIsoExt (R := ℤ) R

set_option maxHeartbeats 565000 in
/-- The actual dual-coefficient cohomology connecting morphism is surjective
when the middle coefficient module is projective. -/
theorem hermitianProjectiveConnecting_surjective (n : ℕ) :
    Function.Surjective (ShortComplex.ShortExact.δ (hA) n (n + 1) rfl) := by
  intro η
  letI : Injective (S.op.map (D)).X₂ :=
    restrictedHermitianDual_injective_of_projective γ hB hP l hl h₁ S.X₂
  let ξ := (p ((D).obj (op S.X₃)) (n + 1)).hom η
  obtain ⟨ξ₀, hξ₀⟩ := Ext.covariant_sequence_exact₁ X (hD)
    (((n + 1 : ℕ) : ℤ).negOnePow • ξ) (Ext.eq_zero_of_injective _) rfl
  let η₀ := (p ((D).obj (op S.X₁)) n).inv ξ₀
  refine ⟨η₀, ?_⟩
  apply (ModuleCat.mono_iff_injective (p ((D).obj (op S.X₃)) (n + 1)).hom).mp inferInstance
  rw [hermitianProjectiveHomologyIsoExt_connecting γ hB hP l hl h₁ S hS X R n η₀]
  have hi : (p ((D).obj (op S.X₁)) n).hom η₀ = ξ₀ :=
    congrArg (fun f ↦ f ξ₀) (p ((D).obj (op S.X₁)) n).inv_hom_id
  rw [hi, hξ₀, smul_smul, Int.units_mul_self, one_smul]

end ClassicalFPP.Representations
