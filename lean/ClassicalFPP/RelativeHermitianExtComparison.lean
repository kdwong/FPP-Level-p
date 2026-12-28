import ClassicalFPP.RelativeHermitianInvolution
import ClassicalFPP.RelativeHermitianExtZero
import ClassicalFPP.RelativeHermitianNativeConnecting
import ClassicalFPP.HermitianConnectingSurjective
import ClassicalFPP.HermitianExtConnecting
import ClassicalFPP.HermitianExtResolutionIndependence
import ClassicalFPP.HermitianCohomologySign

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite WithConv
open ClassicalFPP.RationalComodule ClassicalFPP.Representations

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
  (hQ : Function.Surjective Q.inclusion) (γ : PairConjugation P)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  [HasExt.{u} (Representations.{u} P)] (X : Representations.{u} P)

local notation "J" => relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ
local notation "RX" => J X l hl h₁
local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "DX" => Functor.obj (D) (op X)
local notation "τ" => relativeTensorHermitianCochainIso H P Q hP hi hB hinc hder hQ γ
local notation "p" => projectiveHomologyIsoExt (R := ℤ)
local notation "E" => hermitianExtTransposeEquiv γ hB hP l hl h₁

section Connecting

variable (S : ShortComplex (Representations.{u} P)) (hS : S.ShortExact)

local notation "hA" => relativeHermitianSourceSequence_shortExact
  H P Q hP hi hB hinc hder hQ γ l hl h₁ X S hS
local notation "hBSeq" => relativeHermitianTargetSequence_shortExact
  H P Q hP hi hB hinc hder hQ γ l hl h₁ X S hS
local notation "hD" => restrictedHermitianDual_shortExact γ hB hP l hl h₁ S hS

set_option maxHeartbeats 800000 in
/-- Agreement in one degree implies the prescribed agreement on actual
connecting classes in the next degree. -/
theorem hermitianExtTransposeEquiv_relative_connecting_step (n : ℕ)
    (η : ((RX).complex.linearYonedaObj ℤ ((D).obj (op S.X₁))).homology n)
    (hn : E X S.X₁ (RX) n
        ((p (J S.X₁ l hl h₁) (DX) n).hom
          (HomologicalComplex.homologyMap (τ X S.X₁).hom n η)) =
        hermitianCohomologySign n • (p (RX) ((D).obj (op S.X₁)) n).hom η) :
    E X S.X₃ (RX) (n + 1)
      ((p (J S.X₃ l hl h₁) (DX) (n + 1)).hom
        (HomologicalComplex.homologyMap (τ X S.X₃).hom (n + 1)
          (ShortComplex.ShortExact.δ (hA) n (n + 1) rfl η))) =
      hermitianCohomologySign (n + 1) •
        (p (RX) ((D).obj (op S.X₃)) (n + 1)).hom
          (ShortComplex.ShortExact.δ (hA) n (n + 1) rfl η) := by
  have hc := congrArg (fun f ↦ f η)
    (relativeHermitianConnecting_naturality H P Q hP hi hB hinc hder hQ γ l hl h₁ X S hS n)
  change HomologicalComplex.homologyMap (τ X S.X₃).hom (n + 1)
      (ShortComplex.ShortExact.δ (hA) n (n + 1) rfl η) =
    ShortComplex.ShortExact.δ (hBSeq) n (n + 1) rfl
      (HomologicalComplex.homologyMap (τ X S.X₁).hom n η) at hc
  have hq := (congrArg (p (J S.X₃ l hl h₁) (DX) (n + 1)).hom hc).trans
    (relativeHermitianTargetHomologyIsoExt_connecting
      H P Q hP hi hB hinc hder hQ γ l hl h₁ X S hS n
      (HomologicalComplex.homologyMap (τ X S.X₁).hom n η))
  calc
    _ = E X S.X₃ (RX) (n + 1)
        (hS.extClass.comp
          ((p (J S.X₁ l hl h₁) (DX) n).hom
            (HomologicalComplex.homologyMap (τ X S.X₁).hom n η)) (by omega)) :=
      congrArg (E X S.X₃ (RX) (n + 1)) hq
    _ = (E X S.X₁ (RX) n
        ((p (J S.X₁ l hl h₁) (DX) n).hom
          (HomologicalComplex.homologyMap (τ X S.X₁).hom n η))).comp (hD).extClass rfl :=
      hermitianExtTransposeEquiv_extClass_comp γ hB hP l hl h₁ X (RX) S hS n _
    _ = (hermitianCohomologySign n •
        (p (RX) ((D).obj (op S.X₁)) n).hom η).comp (hD).extClass rfl := by rw [hn]
    _ = _ := by
      let hC := projectiveHomCochainFunctor_map_shortExact ℤ (RX).complex (RX).projective
        (S.op.map (D)) (hD)
      change (hermitianCohomologySign n •
        (p (RX) (S.op.map (D)).X₃ n).hom η).comp (hD).extClass rfl =
        hermitianCohomologySign (n + 1) • (p (RX) (S.op.map (D)).X₁ (n + 1)).hom
          (ShortComplex.ShortExact.δ hC n (n + 1) rfl η)
      rw [projectiveHomologyIsoExt_connecting (RX) (S.op.map (D)) (hD) n η,
        smul_smul, hermitianCohomologySign_succ_mul]
      exact map_zsmul_unit ((hD).extClass.postcomp X rfl) (hermitianCohomologySign n)
        ((p (RX) (S.op.map (D)).X₃ n).hom η)

end Connecting

set_option maxHeartbeats 800000 in
/-- On every class in every degree, ordinary Hermitian Ext transposition
after the reversed relative comparison is the prescribed real unit. -/
theorem hermitianExtTransposeEquiv_relative_inverse (n : ℕ) :
    ∀ (T : Representations.{u} P)
      (η : ((RX).complex.linearYonedaObj ℤ ((D).obj (op T))).homology n),
    E X T (RX) n
      ((p (J T l hl h₁) (DX) n).hom
        (HomologicalComplex.homologyMap (τ X T).hom n η)) =
      hermitianCohomologySign n • (p (RX) ((D).obj (op T)) n).hom η := by
  induction n with
  | zero =>
    intro T η
    have h := hermitianExtTransposeEquiv_relative_zero
      H P Q hP hi hB hinc hder hQ γ l hl h₁ T X
      (HomologicalComplex.homologyMap (τ X T).hom 0 η)
    rw [relativeTensorHermitianCochainIso_homology_swap
      H P Q hP hi hB hinc hder hQ γ X T 0 η] at h
    rw [hermitianCohomologySign, one_smul]
    convert h using 1 <;> rfl
  | succ n ih =>
    intro T η
    let R := J T l hl h₁
    let S := ShortComplex.kernelSequence (R.π.f 0)
    have hS : S.ShortExact :=
      { exact := ShortComplex.kernelSequence_exact _
        epi_g := by change Epi (R.π.f 0); infer_instance }
    letI : Projective S.X₂ := R.projective 0
    obtain ⟨η₀, hη₀⟩ := hermitianProjectiveConnecting_surjective
      γ hB hP l hl h₁ X (RX) S hS n η
    rw [← hη₀]
    exact hermitianExtTransposeEquiv_relative_connecting_step
      H P Q hP hi hB hinc hder hQ γ l hl h₁ X S hS n η₀ (ih S.X₁ η₀)

set_option maxHeartbeats 800000 in
/-- The actual standard relative Hermitian comparison agrees with the
existing ordinary Ext transpose in all degrees, with its explicit real-unit
normalization, independently of the projective resolution used for Ext. -/
theorem hermitianExtTransposeEquiv_relative (T : Representations.{u} P)
    (R : ProjectiveResolution X) (n : ℕ)
    (η : ((J T l hl h₁).complex.linearYonedaObj ℤ (DX)).homology n) :
    E X T R n ((p (J T l hl h₁) (DX) n).hom η) =
      hermitianCohomologySign n • (p (RX) ((D).obj (op T)) n).hom
        (HomologicalComplex.homologyMap (τ T X).hom n η) := by
  rw [hermitianExtTransposeEquiv_resolution γ hB hP l hl h₁ X T R (RX) n]
  have h := hermitianExtTransposeEquiv_relative_inverse
    H P Q hP hi hB hinc hder hQ γ l hl h₁ X n T
    (HomologicalComplex.homologyMap (τ T X).hom n η)
  rw [relativeTensorHermitianCochainIso_homology_swap
    H P Q hP hi hB hinc hder hQ γ T X n η] at h
  exact h

end ClassicalFPP.LieCochain
