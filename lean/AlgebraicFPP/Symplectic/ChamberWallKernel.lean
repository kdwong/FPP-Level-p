import AlgebraicFPP.Symplectic.ChamberLowestNormalization

/-! Reduction of injectivity on the detecting type to the absence of
a normalized kernel vector at a single regular wall. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {s m : ℕ}
local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "globalCoordinates" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "Ray" => Set.Ici (0 : ℝ)

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberDegrees
variable {lam : Weight s}

private local instance chamberLocalTensorGroup (degrees : Weight s) :
    AddCommGroup (⨂[ℂ] j : Fin s, Sym[ℂ]^(degrees j) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
local notation "regPrm" => quaternionicResidualRegularParameters s
local notation "B₀" => quaternionicResidualOrdinaryCompactCoordinates s m regPrm
private local instance : CommRing B₀ := inferInstance
private local instance : Algebra ℂ B₀ := inferInstance
private local instance : Module ℂ B₀ := Algebra.toModule
private local instance : HopfAlgebra ℂ B₀ := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m regPrm).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m regPrm


attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

variable (F : QuaternionicDeformationParameters s m lam) (t : Set.Ici (0 : ℝ))
local notation "chamberFamily" => quaternionicChamberStandardFamily s m lam F.exponentsAt


def WallHasZeroKernel
    (δ τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (KS : AlgebraicKnappSteinFamily chamberFamily) (a b : QuaternionicOrdinaryChamber s)
    (h : KS.regular t.val a b) : Prop :=
  letI := δ.action
  letI := τ.action
  letI := (chamberFamily t.val a).coaction
  letI := (chamberFamily t.val b).coaction
  let A := Representations.toComoduleHom (Representations.morphism_intertwines (KS.operator t.val a b h))
  ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V)
    (c : ℂ), f ≠ 0 → Function.Surjective (compactChamberFrobeniusMap F t δ a f) →
      (∀ (f' : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V) v,
        compactChamberFrobeniusMap F t δ b ((c⁻¹ • A).comp f') v =
          compactChamberFrobeniusMap F t δ a f' v) →
      ∀ (k : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val a).V),
        k ≠ 0 → (∀ z, Representations.linearMap (c⁻¹ • KS.operator t.val a b h) (k z) = 0) → False

variable
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hδ : (originalQuaternionicCompactWeightData (s + m) s).IsHighestWeight δ
      (originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam))
variable (KS : AlgebraicKnappSteinFamily (quaternionicChamberStandardFamily s m lam F.exponentsAt))
variable
    (hChamberEvaluationInjective : ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
        (u : Set.Ici (0 : ℝ)) (a : QuaternionicOrdinaryChamber s) (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V),
        letI := c
        letI := (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val a).coaction
        ∀ (f g : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val a).V),
          (∀ z, quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (f z) =
            quaternionicChamberEvaluation s m lam (F.exponentsAt u.val) a (g z)) → f = g)
    (hChamberLowestMultiplicity : ∀ (v : ℝ) (a : QuaternionicOrdinaryChamber s),
        letI := δ.action
        letI := (quaternionicChamberStandardFamily s m lam F.exponentsAt v a).coaction
        Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s)
          (Fin δ.dim → ℂ) (quaternionicChamberStandardFamily s m lam F.exponentsAt v a).V) = 1)
    (hRootLowestNonzero : ∀ (u : Set.Ici (0 : ℝ)) (a b : QuaternionicOrdinaryChamber s)
        (h : KS.regular u.val a b),
        letI := δ.action
        letI := (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val a).coaction
        letI := (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val b).coaction
        ∃ f : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) (Fin δ.dim → ℂ) (quaternionicChamberStandardFamily s m lam F.exponentsAt u.val a).V,
          (Representations.toComoduleHom (Representations.morphism_intertwines
            (KS.operator u.val a b h))).comp f ≠ 0)

include hδ hChamberEvaluationInjective hChamberLowestMultiplicity hRootLowestNonzero

theorem injective_of_wall_kernel
    (τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (a b : QuaternionicOrdinaryChamber s) (h : KS.regular t.val a b)
    (hK : WallHasZeroKernel F t δ τ KS a b h) :
    letI := τ.action
    letI := (chamberFamily t.val a).coaction
    letI := (chamberFamily t.val b).coaction
    Function.Injective (RationalComodule.postcompose (U := Fin τ.dim → ℂ)
      (Representations.toComoduleHom (Representations.morphism_intertwines
        (KS.operator t.val a b h)))) := by
  letI := τ.action
  letI := (chamberFamily t.val a).coaction
  letI := (chamberFamily t.val b).coaction
  let M (x : QuaternionicOrdinaryChamber s) :=
    letI := (chamberFamily t.val x).coaction
    TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) (chamberFamily t.val x).V
  let A := RationalComodule.postcompose (U := Fin τ.dim → ℂ)
    (Representations.toComoduleHom (Representations.morphism_intertwines (KS.operator t.val a b h)))
  letI : AddCommGroup (M a) := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup (M b) := Module.addCommMonoidToAddCommGroup ℂ
  refine (injective_iff_map_eq_zero A).mpr ?_
  intro k hk
  by_contra hk₀
  letI := δ.action
  obtain ⟨f, c, hf, _, hsurj, hnorm⟩ := hLowestFrobeniusNormalized F t δ hδ KS
    hChamberEvaluationInjective hChamberLowestMultiplicity hRootLowestNonzero a b h
  refine hK f c hf hsurj hnorm k hk₀ ?_
  intro z
  have hz : Representations.linearMap (KS.operator t.val a b h) (k z) = 0 :=
    congrArg (fun g : M b ↦ g z) hk
  change c⁻¹ • Representations.linearMap (KS.operator t.val a b h) (k z) = 0
  rw [hz, smul_zero]

end ClassicalFPP.SectionFive.Chamber
