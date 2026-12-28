import ClassicalFPP.RelativeHermitianExtComparison
import ClassicalFPP.ProjectiveExtZero

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Opposite WithConv
open ClassicalFPP.RationalComodule ClassicalFPP.Representations

namespace ClassicalFPP.LieCochain

set_option allowUnsafeReducibility true in
attribute [local irreducible] relativeTensorHermitianCochainIso
  hermitianExtTransposeEquiv projectiveHomologyIsoExt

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
  (hQ : Function.Surjective Q.inclusion) (γ : PairConjugation P)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  (T X : Representations.{u} P)

local notation "J" => relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ
local notation "RT" => J T l hl h₁
local notation "RX" => J X l hl h₁
local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "DX" => Functor.obj (D) (op X)
local notation "DT" => Functor.obj (D) (op T)
local notation "τ" => relativeTensorHermitianCochainIso H P Q hP hi hB hinc hder hQ γ T X
local notation "MT" => ChainComplex.linearYonedaObj (ProjectiveResolution.complex (RT)) ℤ (DX)
local notation "MX" => ChainComplex.linearYonedaObj (ProjectiveResolution.complex (RX)) ℤ (DT)

/-- The prescribed relative transpose takes every closed standard cochain
to a closed standard cochain, without any positivity hypothesis. -/
theorem relativeTensorHermitianCochainIso_closed (n : ℕ)
    (f : (RT).complex.X n ⟶ DX) (hf : (RT).complex.d (n + 1) n ≫ f = 0) :
    (RX).complex.d (n + 1) n ≫ (τ).hom.f n f = 0 := by
  have h := congrArg (fun a ↦ a f) ((τ).hom.comm n (n + 1))
  change (RX).complex.d (n + 1) n ≫ (τ).hom.f n f =
    (τ).hom.f (n + 1) ((RT).complex.d (n + 1) n ≫ f) at h
  calc
    _ = (τ).hom.f (n + 1) ((RT).complex.d (n + 1) n ≫ f) := h
    _ = (τ).hom.f (n + 1) 0 := congrArg ((τ).hom.f (n + 1)) hf
    _ = 0 := map_zero _

variable [HasExt.{u} (Representations.{u} P)]

set_option maxHeartbeats 800000 in
/-- The existing ordinary Hermitian Ext transpose of every prescribed
standard relative cocycle is its actual relative transpose, multiplied
by the proved real degree normalization. This includes degree zero. -/
theorem hermitianExtTransposeEquiv_relative_extMk (R : ProjectiveResolution X) (n : ℕ)
    (f : (RT).complex.X n ⟶ DX) (hf : (RT).complex.d (n + 1) n ≫ f = 0) :
    hermitianExtTransposeEquiv γ hB hP l hl h₁ X T R n
      ((RT).extMk f (n + 1) rfl hf) =
      hermitianCohomologySign n • (RX).extMk ((τ).hom.f n f) (n + 1) rfl
        (relativeTensorHermitianCochainIso_closed H P Q hP hi hB hinc hder hQ γ l hl h₁ T X n f hf) := by
  let α := (MT).cyclesMk f (n + 1) (CochainComplex.next ℕ n) hf
  let β := HomologicalComplex.cyclesMap (τ).hom n α
  have ha : (MT).iCycles n α = f :=
    (MT).i_cyclesMk f (n + 1) (CochainComplex.next ℕ n) hf
  have hb : (MX).iCycles n β = (τ).hom.f n f :=
    (congrArg (fun a ↦ a α) (HomologicalComplex.cyclesMap_i (τ).hom n)).trans
      (congrArg ((τ).hom.f n) ha)
  have hc : HomologicalComplex.homologyMap (τ).hom n ((MT).homologyπ n α) =
      (MX).homologyπ n β :=
    congrArg (fun a ↦ a α) (HomologicalComplex.homologyπ_naturality (τ).hom n)
  have h := hermitianExtTransposeEquiv_relative
    H P Q hP hi hB hinc hder hQ γ l hl h₁ X T R n ((MT).homologyπ n α)
  rw [projectiveHomologyIsoExt_apply_cycle (RT) (DX) n α f ha hf, hc,
    projectiveHomologyIsoExt_apply_cycle (RX) (DT) n β ((τ).hom.f n f) hb
      (relativeTensorHermitianCochainIso_closed H P Q hP hi hB hinc hder hQ γ l hl h₁ T X n f hf)] at h
  exact h

end ClassicalFPP.LieCochain
