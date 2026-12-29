import SharedGK.Modules.Basic
import ClassicalFPP.CompactTypeHighestCoinvariants

noncomputable section

open LieAlgebra LieModule TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]

local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "RT" => actionCoinvariantRelations
  ((OT).action.toLinearMap.comp (Q.compactOppositeNilradical).incl.toLinearMap)
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local notation "cQT" => Q.compactOppositeNilradicalCoinvariantCoaction hC hB (OT)

private theorem simple_of_quotient_differential
    {L V : Type u} [AddCommGroup V] [Module ℂ V]
    (d : L → Module.End ℂ V) (m : Set L) (R : Submodule ℂ V)
    (c : TauCeti.Comodule ℂ B (V ⧸ R))
    (h : ∀ U : Submodule ℂ (V ⧸ R),
      (∀ X ∈ m, ∀ v : V, R.mkQ v ∈ U → R.mkQ (d X v) ∈ U) → U = ⊥ ∨ U = ⊤)
    (he : ∀ X ∈ m, ∃ D : AlgebraicGroupLieAlgebra ℂ B, ∀ v : V,
      letI := c
      lieAction (B := B) (V ⧸ R) D (R.mkQ v) = R.mkQ (d X v)) :
    letI := c
    ∀ S : TauCeti.Subcomodule ℂ B (V ⧸ R), S = ⊥ ∨ S = ⊤ := by
  letI := c
  intro S
  have hs : ∀ X ∈ m, ∀ v : V, R.mkQ v ∈ S.toSubmodule →
      R.mkQ (d X v) ∈ S.toSubmodule := by
    intro X hx v hv
    obtain ⟨D,hD⟩ := he X hx
    have hi := differential_natural D S.subtype (⟨R.mkQ v,hv⟩ : S)
    have hm := (coactComponent (tangentFunctional B D) (⟨R.mkQ v,hv⟩ : S)).property
    exact ((hD v).symm.trans hi).symm ▸ hm
  rcases h S.toSubmodule hs with hS | hS
  · exact Or.inl (TauCeti.Subcomodule.toSubmodule_eq_bot.mp hS)
  · exact Or.inr (TauCeti.Subcomodule.toSubmodule_eq_top.mp hS)

include hC hB

/-- The original rational compact nilradical quotient is nonzero and simple
once the actual compact grading decomposition and a maximal eigenvalue are
known. No positive Hermitian reference form is required. -/
theorem compactType_nilradicalCoinvariants_simple_of_grading
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1) (hT : T.IsIrreducible)
    (z : ℂ) (hdiag : (⨆ t : ℂ, (T.action Q.compactGradingElement).eigenspace t) = ⊤)
    (hmax : ∀ t : ℂ, z.re < t.re → (T.action Q.compactGradingElement).eigenspace t = ⊥)
    (hne : (T.action Q.compactGradingElement).eigenspace z ≠ ⊥) :
    letI := cQT
    Nontrivial (QT) ∧ ∀ S : TauCeti.Subcomodule ℂ B (QT), S = ⊥ ∨ S = ⊤ := by
  letI := cQT
  letI := LieRingModule.compLieHom T.V T.action
  letI := LieModule.compLieHom T.V T.action
  letI := P.compactType_lieIrreducible_of_connected hC T hconn hT
  have hn : (Q.oppositeRadical.comap P.k.incl).toSubmodule ≤
      ⨆ w : {w : ℂ // w.re < 0}, Q.compactGradingAction.eigenspace (- -w.1) := by
    change Q.compactOppositeRadicalSubspace ≤ _
    rw [Q.compactOppositeRadicalSubspace_eq_gradingPart]
    refine iSup₂_le fun w hw ↦ le_iSup_of_le (⟨w, hw⟩ : {w : ℂ // w.re < 0}) ?_
    simp only [neg_neg]
    exact le_rfl
  have hb : (Q.q.comap P.k.incl).toSubmodule ≤ (Q.l.comap P.k.incl).toSubmodule ⊔
      ⨆ w : {w : ℂ // 0 < w.re}, Q.compactGradingAction.eigenspace w.1 := by
    apply Q.compactParabolic_le_levi_sup_positiveGrading.trans
    refine sup_le_sup le_rfl (iSup₂_le fun w hw ↦ ?_)
    exact le_iSup (fun w : {w : ℂ // 0 < w.re} ↦ Q.compactGradingAction.eigenspace w.1) ⟨w, hw⟩
  have hcrit : Nontrivial (QT) ∧ ∀ U : Submodule ℂ (QT),
      (∀ X : P.k, X ∈ Q.l.comap P.k.incl → ∀ v : T.V,
        (RT).mkQ v ∈ U → (RT).mkQ (T.action X v) ∈ U) → U = ⊥ ∨ U = ⊤ := by
    let assertion (S : Submodule ℂ T.V) : Prop := Nontrivial (T.V ⧸ S) ∧
      ∀ U : Submodule ℂ (T.V ⧸ S),
        (∀ X : P.k, X ∈ Q.l.comap P.k.incl → ∀ v : T.V,
          S.mkQ v ∈ U → S.mkQ (T.action X v) ∈ U) → U = ⊥ ∨ U = ⊤
    change assertion (RT)
    refine (congrArg assertion (Q.compactType_nilradicalRelations_eq hC hB T)).mpr ?_
    exact actionCoinvariants_irreducible_of_maximalEigenspace
      (Q.oppositeRadical.comap P.k.incl) (Q.q.comap P.k.incl) (Q.l.comap P.k.incl)
      Q.compactParabolic_sup_opposite_eq_top Q.compactGradingElement
      (fun w : {w : ℂ // w.re < 0} ↦ -w.1) (fun w : {w : ℂ // 0 < w.re} ↦ w.1)
      (fun w ↦ by simpa only [Complex.neg_re] using neg_pos.mpr w.property)
      (fun w ↦ w.property) hn hb Q.compactLevi_grading_lie_eq_zero z hdiag hmax hne
  refine ⟨hcrit.1,simple_of_quotient_differential (fun X : P.k ↦ T.action X)
    (Q.l.comap P.k.incl : Set P.k) (RT) (cQT) hcrit.2 ?_⟩
  intro X hX
  have hx : X ∈ (Q.compactLeviTangent hC).toSubmodule := by
    rw [Q.compactLeviTangent_toSubmodule hC]
    exact hX
  obtain ⟨D,rfl⟩ := hx
  exact ⟨D, Q.compactType_nilradicalProjection_differential hC hB T D⟩

end ClassicalFPP.ProperThetaStableParabolic
