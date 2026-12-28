import ClassicalFPP.HermitianCochainConnecting

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite WithConv
open ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

set_option allowUnsafeReducibility true in
attribute [local irreducible] projectiveHomologyIsoExt injectiveHomologyIsoExt
  hermitianExtTransposeEquiv hermitianResolutionTransposeCochainIso
  restrictedHermitianDual_injectiveResolution

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  [HasExt.{u} (Representations.{u} P)] (X : Representations.{u} P) (R : ProjectiveResolution X)
  (S : ShortComplex (Representations.{u} P)) (hS : S.ShortExact)

local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "I" => restrictedHermitianDual_injectiveResolution γ hB hP l hl h₁ X R
local notation "τ" => hermitianResolutionTransposeCochainIso γ hB hP l hl h₁ X R
local notation "i" => injectiveHomologyIsoExt (R := ℤ) (I)
local notation "p" => projectiveHomologyIsoExt (R := ℤ) R
local notation "E" => fun T n ↦ hermitianExtTransposeEquiv γ hB hP l hl h₁ X T R n
local notation "hD" => restrictedHermitianDual_shortExact γ hB hP l hl h₁ S hS
local notation "hA" => injectiveHomCochainFunctor_map_shortExact ℤ (I) S hS
local notation "hBSeq" => projectiveHomCochainFunctor_map_shortExact ℤ R.complex R.projective
  (S.op.map (D)) (hD)

set_option maxHeartbeats 800000 in
/-- The existing ordinary Hermitian Ext transpose converts first-variable
connecting composition into the actual dual coefficient connecting composition. -/
theorem hermitianExtTransposeEquiv_extClass_comp (n : ℕ)
    (ξ : Abelian.Ext S.X₁ ((D).obj (op X)) n) :
    (E S.X₃ (n + 1)) (hS.extClass.comp ξ (by omega)) =
      ((E S.X₁ n) ξ).comp (hD).extClass rfl := by
  let η := (i S.X₁ n).inv ξ
  have hi : (i S.X₁ n).hom η = ξ :=
    congrArg (fun f ↦ f ξ) (i S.X₁ n).inv_hom_id
  have hc :
      (E S.X₃ (n + 1)) ((i S.X₃ (n + 1)).hom
        (ShortComplex.ShortExact.δ (hA) n (n + 1) rfl η)) =
      (p ((D).obj (op S.X₃)) (n + 1)).hom
        (ShortComplex.ShortExact.δ (hBSeq) n (n + 1) rfl
          (HomologicalComplex.homologyMap (τ S.X₁).hom n η)) := by
    rw [hermitianExtTransposeEquiv_resolution_apply]
    have hi' :
        (i S.X₃ (n + 1)).inv ((i S.X₃ (n + 1)).hom
          (ShortComplex.ShortExact.δ (hA) n (n + 1) rfl η)) =
            ShortComplex.ShortExact.δ (hA) n (n + 1) rfl η :=
      congrArg (fun f ↦ f (ShortComplex.ShortExact.δ (hA) n (n + 1) rfl η))
        (i S.X₃ (n + 1)).hom_inv_id
    rw [hi']
    exact congrArg (p ((D).obj (op S.X₃)) (n + 1)).hom
      (congrArg (fun f ↦ f η)
        (hermitianTransposeConnecting_naturality γ hB hP l hl h₁ X R S hS n))
  have ha := hermitianInjectiveHomologyIsoExt_connecting
    γ hB hP l hl h₁ S hS X R n η
  have hb := hermitianProjectiveHomologyIsoExt_connecting
    γ hB hP l hl h₁ S hS X R n
      (HomologicalComplex.homologyMap (τ S.X₁).hom n η)
  have he :
      (p ((D).obj (op S.X₁)) n).hom
        (HomologicalComplex.homologyMap (τ S.X₁).hom n η) = (E S.X₁ n) ξ :=
    (hermitianExtTransposeEquiv_resolution_apply γ hB hP l hl h₁ X R S.X₁ n ξ).symm
  rw [ha, hi, hb, he, map_zsmul_unit] at hc
  have hs := congrArg (fun e ↦ ((n + 1 : ℕ) : ℤ).negOnePow • e) hc
  simpa only [smul_smul, Int.units_mul_self, one_smul] using hs

end ClassicalFPP.Representations
