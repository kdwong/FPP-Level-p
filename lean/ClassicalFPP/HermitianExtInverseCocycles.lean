import ClassicalFPP.HermitianExtComplexCocycles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite WithConv ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

set_option allowUnsafeReducibility true in
attribute [local irreducible] hermitianExtTransposeEquiv

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  [HasExt.{u} (Representations.{u} P)]
  (X T : Representations.{u} P) (R : ProjectiveResolution X)

local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "I" => restrictedHermitianDual_injectiveResolution γ hB hP l hl h₁ X R
local notation "N" => injectiveExtCochains (R := ℂ) (I) T
local notation "M" => ChainComplex.linearYonedaObj R.complex ℂ (Functor.obj (D) (op T))
local notation "tr" => restrictedHermitianTranspose γ hB hP

set_option maxHeartbeats 740000 in
/-- Every prescribed projective cocycle has an actual dual injective
cocycle whose term is its ordinary Hermitian transpose and whose class
maps to the prescribed class under the existing Ext transpose. -/
theorem exists_hermitianExtTranspose_inverse_complex_cocycle (n : ℕ) (θ : (M).cycles n) :
    ∃ α : (N).cycles n,
      (N).iCycles n α = tr ((M).iCycles n θ) ∧
      hermitianExtTransposeEquiv γ hB hP l hl h₁ X T R n
        ((injectiveHomologyIsoExt (R := ℂ) (I) T n).hom ((N).homologyπ n α)) =
        (projectiveHomologyIsoExt (R := ℂ) R ((D).obj (op T)) n).hom
          ((M).homologyπ n θ) := by
  let g := (M).iCycles n θ
  have hg : R.complex.d (n + 1) n ≫ g = 0 :=
    congrArg (fun f ↦ f θ) ((M).iCycles_d n (n + 1))
  let a := tr g
  have ha : a ≫ (I).cocomplex.d n (n + 1) = 0 := by
    change tr g ≫ (D).map (R.complex.d (n + 1) n).op = 0
    calc
      _ = tr (R.complex.d (n + 1) n ≫ g) :=
        (restrictedHermitianTranspose_precompose γ hB hP (R.complex.d (n + 1) n) g).symm
      _ = tr (0 : R.complex.X (n + 1) ⟶ (D).obj (op T)) := congrArg (tr) hg
      _ = 0 := (restrictedHermitianTransposeAddEquiv γ hB hP (R.complex.X (n + 1)) T).map_zero
  let α := (N).cyclesMk a (n + 1) (CochainComplex.next ℕ n) ha
  have hα : (N).iCycles n α = a :=
    (N).i_cyclesMk a (n + 1) (CochainComplex.next ℕ n) ha
  obtain ⟨θ', hc, ht, _⟩ := exists_hermitianExtTranspose_complex_cocycle γ hB hP l hl h₁ X T R n α
  have ht' : (M).iCycles n θ' = g :=
    ht.trans ((congrArg (tr) hα).trans (restrictedHermitianTranspose_involutive γ hB hP g))
  have he : θ' = θ := (ModuleCat.mono_iff_injective ((M).iCycles n)).mp inferInstance ht'
  rw [he] at hc
  exact ⟨α, hα, hc⟩

end ClassicalFPP.Representations
