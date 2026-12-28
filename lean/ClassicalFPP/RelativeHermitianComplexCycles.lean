import ClassicalFPP.RelativeHermitianNativeTranspose
import ClassicalFPP.RelativePairResolutionCoherence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite WithConv ClassicalFPP.RationalComodule ClassicalFPP.Representations

namespace ClassicalFPP.LieCochain

set_option allowUnsafeReducibility true in
attribute [local irreducible] projectiveHomologyIsoExt hermitianExtTransposeEquiv
  relativeTensorHermitianCochainIso

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      TauCeti.Comodule.coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) (hred : IsLinearlyReductive.{u} B)
  (γ : PairConjugation P)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  [HasExt.{u} (Representations.{u} P)]
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V] (X : Representations.{u} P)
  (R : ProjectiveResolution X)

local notation "RT" => relativePairProjectiveResolutionTensor H P Q hP hi hB hinc hder hQ hred T
local notation "RX" => relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ X l hl h₁
local notation "DX" => restrictedHermitianDual X γ hB hP
local notation "DT" => restrictedHermitianDual T γ hB hP
local notation "M" => ChainComplex.linearYonedaObj (ProjectiveResolution.complex (RT)) ℂ (DX)
local notation "N" => ChainComplex.linearYonedaObj (ProjectiveResolution.complex (RX)) ℂ (DT)
local notation "τ" => relativeTensorHermitianCochainIso H P Q hP hi hB hinc hder hQ γ T X
local notation "E" => hermitianExtTransposeEquiv γ hB hP l hl h₁ X T R

/-- The proved normalized transpose formula applies directly to complex
cycles of the established finite-coefficient standard resolution. -/
theorem hermitianExtTransposeEquiv_relative_complex_cycle (n : ℕ) (z : (M).cycles n)
    (f : (RT).complex.X n ⟶ DX) (hz : (M).iCycles n z = f)
    (hf : (RT).complex.d (n + 1) n ≫ f = 0) :
    (E n) ((projectiveHomologyIsoExt (R := ℂ) (RT) (DX) n).hom ((M).homologyπ n z)) =
      hermitianCohomologySign n • (RX).extMk ((τ).hom.f n f) (n + 1) rfl
        (relativeTensorHermitianCochainIso_closed H P Q hP hi hB hinc hder hQ γ l hl h₁ T X n f hf) := by
  rw [projectiveHomologyIsoExt_apply_cycle_linear (RT) (DX) n z f hz hf]
  change (E n) ((relativePairProjectiveResolutionArbitrary
    H P Q hP hi hB hinc hder hQ T l hl h₁).extMk f (n + 1) rfl hf) = _
  exact hermitianExtTransposeEquiv_relative_extMk H P Q hP hi hB hinc hder hQ γ l hl h₁ T X R n f hf

/-- Every prescribed complex cycle has an actual standard-relative
transposed complex cycle, with the proved Ext normalization in every degree. -/
theorem exists_hermitianExtTranspose_relative_complex_cocycle (n : ℕ) (z : (M).cycles n) :
    ∃ ψ : (N).cycles n,
      (N).iCycles n ψ = (τ).hom.f n ((M).iCycles n z) ∧
      (E n) ((projectiveHomologyIsoExt (R := ℂ) (RT) (DX) n).hom ((M).homologyπ n z)) =
        hermitianCohomologySign n •
          (projectiveHomologyIsoExt (R := ℂ) (RX) (DT) n).hom ((N).homologyπ n ψ) := by
  let f := (M).iCycles n z
  have hf : (RT).complex.d (n + 1) n ≫ f = 0 :=
    congrArg (fun a ↦ a z) ((M).iCycles_d n (n + 1))
  let g := (τ).hom.f n f
  have hg : (RX).complex.d (n + 1) n ≫ g = 0 :=
    relativeTensorHermitianCochainIso_closed H P Q hP hi hB hinc hder hQ γ l hl h₁ T X n f hf
  let ψ := (N).cyclesMk g (n + 1) (CochainComplex.next ℕ n) hg
  have hψ : (N).iCycles n ψ = g :=
    (N).i_cyclesMk g (n + 1) (CochainComplex.next ℕ n) hg
  refine ⟨ψ, hψ, ?_⟩
  rw [projectiveHomologyIsoExt_apply_cycle_linear (RX) (DT) n ψ g hψ hg]
  exact hermitianExtTransposeEquiv_relative_complex_cycle H P Q hP hi hB hinc hder hQ hred γ l hl h₁
    T X R n z f rfl hf

end ClassicalFPP.LieCochain
