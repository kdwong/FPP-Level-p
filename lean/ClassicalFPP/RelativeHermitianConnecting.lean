import ClassicalFPP.ProjectiveHomCochainExact
import ClassicalFPP.RelativeHermitianCoefficientNaturality

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite WithConv
open ClassicalFPP.RationalComodule ClassicalFPP.Representations

namespace ClassicalFPP.LieCochain

set_option allowUnsafeReducibility true in
attribute [local irreducible] relativeTensorHermitianCochainIso

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      TauCeti.Comodule.coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) (γ : PairConjugation P)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  (T : Representations.{u} P)

local notation "RT" => relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ T l hl h₁
local notation "K" => relativePairComplex H P Q hP hi hB hinc hder
local notation "KT" => Functor.obj (Functor.mapHomologicalComplex
  (tensorRight T hB) (ComplexShape.down ℕ)) (K)
local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "DT" => restrictedHermitianDual T γ hB hP
local notation "τ" => relativeTensorHermitianCochainIso H P Q hP hi hB hinc hder hQ γ T
local notation "r" => relativePairArbitraryResolutionHom H P Q hP hi hB hinc hder hQ

/-- The actual relative Hom cochain sequence obtained by Hermitian-dualizing
a coefficient sequence and applying Hom from the fixed projective resolution. -/
def relativeHermitianSourceSequence (S : ShortComplex (Representations.{u} P)) :
    ShortComplex (CochainComplex (ModuleCat.{u} ℤ) ℕ) :=
  (S.op.map (D)).map (homCochainFunctor ℤ (KT))

local notation "A" => relativeHermitianSourceSequence H P Q hP hi hB hinc hder γ T

include hQ l hl h₁ in
/-- A coefficient short exact sequence gives a short exact source cochain sequence. -/
theorem relativeHermitianSourceSequence_shortExact (S : ShortComplex (Representations.{u} P))
    (hS : S.ShortExact) : (A S).ShortExact := by
  letI : (D).PreservesHomology := restrictedHermitianDualFunctor_preservesHomology γ hB hP l hl h₁
  letI : PreservesFiniteLimits (D) := Functor.preservesFiniteLimits_of_preservesHomology (D)
  letI : PreservesFiniteColimits (D) := Functor.preservesFiniteColimits_of_preservesHomology (D)
  exact projectiveHomCochainFunctor_map_shortExact ℤ (KT) (RT).projective
    (S.op.map (D)) (hS.op.map_of_exact (D))

private theorem targetSequence_zero (S : ShortComplex (Representations.{u} P)) :
    linearYonedaObjPrecomp (R := ℤ) (r S.X₂ S.g l hl h₁).hom (DT) ≫
      linearYonedaObjPrecomp (R := ℤ) (r S.X₁ S.f l hl h₁).hom (DT) = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change tensorRightFactorMap hB ((K).X n) S.f ≫
    (tensorRightFactorMap hB ((K).X n) S.g ≫ f) = 0
  apply Representations.hom_ext
  apply TensorProduct.ext'
  intro k x
  change linearMap f (k ⊗ₜ[ℂ] linearMap S.g (linearMap S.f x)) = 0
  have hz : linearMap S.g (linearMap S.f x) = 0 := congrArg (fun a ↦ linearMap a x) S.zero
  rw [hz, TensorProduct.tmul_zero, map_zero]

/-- The actual contravariant relative cochain sequence, using the prescribed
maps of the arbitrary-coefficient standard resolutions. -/
def relativeHermitianTargetSequence (S : ShortComplex (Representations.{u} P)) :
    ShortComplex (CochainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk
    (linearYonedaObjPrecomp (R := ℤ) (r S.X₂ S.g l hl h₁).hom (DT))
    (linearYonedaObjPrecomp (R := ℤ) (r S.X₁ S.f l hl h₁).hom (DT))
    (targetSequence_zero H P Q hP hi hB hinc hder hQ γ l hl h₁ T S)

local notation "BSeq" => relativeHermitianTargetSequence H P Q hP hi hB hinc hder hQ γ l hl h₁ T

set_option maxHeartbeats 800000 in
/-- The relative Hermitian cochain isomorphisms identify the entire coefficient sequence. -/
def relativeHermitianSequenceIso (S : ShortComplex (Representations.{u} P)) : A S ≅ BSeq S := by
  refine ShortComplex.isoMk (τ S.X₃) (τ S.X₂) (τ S.X₁) ?_ ?_
  · change (τ S.X₃).hom ≫ linearYonedaObjPrecomp (R := ℤ) (r S.X₂ S.g l hl h₁).hom (DT) =
      linearYonedaObjPostcomp (R := ℤ) (KT) ((D).map S.g.op) ≫ (τ S.X₂).hom
    exact (relativeTensorHermitianCochainIso_naturality_left
      H P Q hP hi hB hinc hder hQ γ T S.X₃ l hl h₁ S.g).symm
  · change (τ S.X₂).hom ≫ linearYonedaObjPrecomp (R := ℤ) (r S.X₁ S.f l hl h₁).hom (DT) =
      linearYonedaObjPostcomp (R := ℤ) (KT) ((D).map S.f.op) ≫ (τ S.X₁).hom
    exact (relativeTensorHermitianCochainIso_naturality_left
      H P Q hP hi hB hinc hder hQ γ T S.X₂ l hl h₁ S.f).symm

/-- The target relative cochain sequence is short exact for arbitrary coefficients. -/
theorem relativeHermitianTargetSequence_shortExact (S : ShortComplex (Representations.{u} P))
    (hS : S.ShortExact) : (BSeq S).ShortExact :=
  (ShortComplex.shortExact_iff_of_iso
    (relativeHermitianSequenceIso H P Q hP hi hB hinc hder hQ γ l hl h₁ T S)).mp
      (relativeHermitianSourceSequence_shortExact H P Q hP hi hB hinc hder hQ γ l hl h₁ T S hS)

set_option maxHeartbeats 800000 in
/-- Relative Hermitian transposition commutes with the actual cohomology
connecting morphisms in every degree. -/
theorem relativeHermitianConnecting_naturality (S : ShortComplex (Representations.{u} P))
    (hS : S.ShortExact) (n : ℕ) :
    ShortComplex.ShortExact.δ
      (relativeHermitianSourceSequence_shortExact H P Q hP hi hB hinc hder hQ γ l hl h₁ T S hS)
        n (n + 1) rfl ≫ HomologicalComplex.homologyMap (τ S.X₃).hom (n + 1) =
      HomologicalComplex.homologyMap (τ S.X₁).hom n ≫
        ShortComplex.ShortExact.δ
        (relativeHermitianTargetSequence_shortExact H P Q hP hi hB hinc hder hQ γ l hl h₁ T S hS)
          n (n + 1) rfl :=
  HomologicalComplex.HomologySequence.δ_naturality
    (relativeHermitianSequenceIso H P Q hP hi hB hinc hder hQ γ l hl h₁ T S).hom
    (relativeHermitianSourceSequence_shortExact H P Q hP hi hB hinc hder hQ γ l hl h₁ T S hS)
    (relativeHermitianTargetSequence_shortExact H P Q hP hi hB hinc hder hQ γ l hl h₁ T S hS)
    n (n + 1) rfl

end ClassicalFPP.LieCochain
