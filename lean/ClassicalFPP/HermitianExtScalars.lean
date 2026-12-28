import ClassicalFPP.HermitianExtComplexCocycles

noncomputable section

open CategoryTheory Opposite WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.RationalComodule
open scoped ComplexConjugate

namespace ClassicalFPP.Representations

set_option allowUnsafeReducibility true in
attribute [local irreducible] hermitianExtTransposeEquiv projectiveHomologyIsoExt injectiveHomologyIsoExt

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  [HasExt.{u} (Representations.{u} P)]
  (X T : Representations.{u} P) (R : ProjectiveResolution X)

local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "I" => restrictedHermitianDual_injectiveResolution γ hB hP l hl h₁ X R
local notation "N" => injectiveExtCochains (R := ℂ) (I) T
local notation "M" => ChainComplex.linearYonedaObj R.complex ℂ (Functor.obj (D) (op T))

set_option backward.isDefEq.respectTransparency false in
/-- Hermitian transposition conjugates complex scalars on ordinary Ext in every degree. -/
theorem hermitianExtTransposeEquiv_smul (n : ℕ) (c : ℂ)
    (ξ : Abelian.Ext T ((D).obj (op X)) n) :
    hermitianExtTransposeEquiv γ hB hP l hl h₁ X T R n (c • ξ) =
      conj c • hermitianExtTransposeEquiv γ hB hP l hl h₁ X T R n ξ := by
  let i := injectiveHomologyIsoExt (R := ℂ) (I) T n
  let p := projectiveHomologyIsoExt (R := ℂ) R ((D).obj (op T)) n
  obtain ⟨α, hα⟩ := (ModuleCat.epi_iff_surjective ((N).homologyπ n)).mp inferInstance (i.inv ξ)
  have hi : i.hom (i.inv ξ) = ξ := congrArg (fun f ↦ f ξ) i.inv_hom_id
  have hξ : i.hom ((N).homologyπ n α) = ξ := (congrArg i.hom hα).trans hi
  have hc : i.hom ((N).homologyπ n (c • α)) = c • ξ := by
    simp only [map_smul, hξ]
  obtain ⟨ψ, hψ, ht, _⟩ := exists_hermitianExtTranspose_complex_cocycle
    γ hB hP l hl h₁ X T R n α
  obtain ⟨ψc, hψc, htc, _⟩ := exists_hermitianExtTranspose_complex_cocycle
    γ hB hP l hl h₁ X T R n (c • α)
  have hterm : (M).iCycles n ψc = (M).iCycles n (conj c • ψ) := by
    simp only [htc, map_smul, ht]
    exact restrictedHermitianTranspose_smul (Y := R.complex.X n) γ hB hP c ((N).iCycles n α)
  have hcycle : ψc = conj c • ψ :=
    (ModuleCat.mono_iff_injective ((M).iCycles n)).mp inferInstance hterm
  change hermitianExtTransposeEquiv γ hB hP l hl h₁ X T R n (i.hom ((N).homologyπ n α)) = _ at hψ
  change hermitianExtTransposeEquiv γ hB hP l hl h₁ X T R n (i.hom ((N).homologyπ n (c • α))) = _ at hψc
  rw [hξ] at hψ
  rw [hc, hcycle] at hψc
  have hp : p.hom ((M).homologyπ n (conj c • ψ)) = conj c • p.hom ((M).homologyπ n ψ) := by
    simp only [map_smul]
  exact hψc.trans (hp.trans (congrArg (fun z ↦ conj c • z) hψ.symm))

end ClassicalFPP.Representations
