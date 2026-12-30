import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ChamberEndUnique
import ClassicalFPP.SectionFiveQuaternionicChamberLemmas
import ClassicalFPP.SectionFiveQuaternionicDeformationParameters
import ClassicalFPP.SectionFiveQuaternionicRankOneRestriction
import ClassicalFPP.SectionFiveExchangeAmbientCore

/-! The restriction to the exchange algebra is determined by evaluation on its compact types. -/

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

theorem hExchangeCompactSpan :
    exchangeUpperParabolic.toSubmodule ⊔ exchangeLie.incl.range.toSubmodule = ⊤ := by
  apply top_unique
  intro X _
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
  let C := Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sumCongr e e)
  let L := symplecticCoordinateLieEquiv e
  obtain ⟨P, K, hsum, hK, hP, _⟩ :=
    symplectic_upper_compact_decomposition (Fin 1) (Fin 1) (C.symm X)
  have hLower (u v : Fin 1 ⊕ Fin 1) :
      (quaternionicCompactBlockCoordinates (Fin 1) (Fin 1) P) (.inr u) (.inl v) = 0 := by
    rw [hP]
    rfl
  have hParabolic : C P ∈ exchangeUpperParabolic := by
    intro u v huv
    have h := (by decide : ∀ i j : Fin 2, ¬ i ≤ j → i = 1 ∧ j = 0)
      (exchangePlane u) (exchangePlane v) huv
    rcases u with u | u <;> rcases v with v | v
    all_goals
      have hu : u = 1 := h.1
      have hv : v = 0 := h.2
      subst u
      subst v
    · exact hLower (.inl 0) (.inl 0)
    · exact hLower (.inl 0) (.inr 0)
    · exact hLower (.inr 0) (.inl 0)
    · exact hLower (.inr 0) (.inr 0)
  have hCompact : C K ∈ exchangeLie.incl.range.toSubmodule :=
    ⟨L ⟨K, hK⟩, rfl⟩
  have hX : X = C P + C K := by
    simpa only [AlgEquiv.apply_symm_apply, map_add] using congrArg C hsum
  rw [hX]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hParabolic)
    (Submodule.mem_sup_right hCompact)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberStandardFamily quaternionicChamberStandardModule
  quaternionicResidualOrdinaryStandardModule CartanPair.parameterMemberEval CartanPair.ordinaryMemberEvaluation

open private coefficient_of_restriction from AlgebraicFPP.Symplectic.ChamberEndUnique

theorem hExchangeCompactCoefficientUnique
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (a : QuaternionicOrdinaryChamber s) (e : Fin 2 ↪ Fin s)
    (hadj : (e 0).val = (e 1).val + 1)
    (ρ : exchangeLie →ₗ⁅ℂ⁆ Module.End ℂ V)
    (f f' : V →ₗ[ℂ] (chamberFamily t.val a).V)
    (hf : ∀ X v, f (ρ X v) = (chamberFamily t.val a).action
      (exchangeAmbientLieHom s m e X.val) (f v))
    (hf' : ∀ X v, f' (ρ X v) = (chamberFamily t.val a).action
      (exchangeAmbientLieHom s m e X.val) (f' v))
    (he : ∀ v, quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a (f v) =
      quaternionicChamberEvaluation s m lam (F.exponentsAt t.val) a (f' v)) :
    ∀ v, quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a
        (exchangeAmbientLieHom s m e) (f v) =
      quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a
        (exchangeAmbientLieHom s m e) (f' v) := by
  have horder : Antitone (fun j ↦ quaternionicResidualRegularParameters s (e j)) := by
    apply Fin.antitone_iff_succ_le.mpr
    intro j
    rw [Subsingleton.elim j 0]
    change ((e 1).val : ℝ) + 1 ≤ ((e 0).val : ℝ) + 1
    rw [hadj]
    exact add_le_add (Nat.cast_le.mpr (Nat.le_succ _)) le_rfl
  exact coefficient_of_restriction (originalQuaternionicSymplecticCartanPair (s + m) s)
    (quaternionicResidualOrdinaryLeviPair s m regPrm)
    (quaternionicResidualOrdinaryNormalizedData s m regPrm)
    (quaternionicResidualOrdinaryStandardParameters s m (quaternionicChamberDegrees a lam)
      (quaternionicChamberExponents a (F.exponentsAt t.val)))
    (quaternionicResidualOrdinarySymmetricCoefficient s m (quaternionicChamberDegrees a lam))
    exchangeUpperParabolic (exchangeAmbientLieHom s m e)
    (exchangeAmbientNormalizedParabolicHom s m e horder)
    (exchangeAmbientNormalizedParabolicHom_val s m e horder)
    exchangeLie.incl hExchangeCompactSpan ρ
    (quaternionicChamberFibreCoordinates s m lam a)
    (quaternionicChamberCoefficientRestriction s m lam F.exponentsAt t.val a
      (exchangeAmbientLieHom s m e))
    (fun _ _ ↦ rfl) f f' hf hf' he

end ClassicalFPP.SectionFive.Chamber
