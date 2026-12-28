import ClassicalFPP.HighestGradingCoinvariants
import ClassicalFPP.ConnectedLieSubspaces
import ClassicalFPP.CompactBottomLayerQuotientInvariant
import ClassicalFPP.ExternalBottomLayer

noncomputable section

open LieAlgebra LieModule TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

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
local notation "R" => actionCoinvariantRelations
  ((OT).action.toLinearMap.comp (Q.compactOppositeNilradical).incl.toLinearMap)
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local notation "cQT" => Q.compactOppositeNilradicalCoinvariantCoaction hC hB (OT)

/-- The canonical projection to the actual compact nilradical quotient. -/
def compactType_nilradicalProjection :
    letI : TauCeti.Comodule ℂ B T.V := (OT).coaction
    letI := cQT
    Hom ℂ B T.V (QT) := by
  letI : TauCeti.Comodule ℂ B T.V := (OT).coaction
  letI := cQT
  refine ⟨(R).mkQ, ?_⟩
  apply colinear_of_algebraicPoints hB
  intro p v
  exact (Q.compactOppositeNilradicalCoinvariant_atPoint_mkQ hC hB (OT) p v).symm

/-- The original quotient projection intertwines the actual compact Levi
tangent action with the original compact type action. -/
theorem compactType_nilradicalProjection_differential
    (Y : AlgebraicGroupLieAlgebra ℂ B) (v : T.V) :
    letI := cQT
    lieAction (B := B) (QT) Y ((R).mkQ v) =
      (R).mkQ (T.action ((Q.compactLieAtLeviGroup hC).inclusion Y) v) := by
  letI : TauCeti.Comodule ℂ B T.V := (OT).coaction
  letI := cQT
  have he := differential_natural Y (Q.compactType_nilradicalProjection hC hB T) v
  have hd := LinearMap.congr_fun ((OT).differential Y) v
  exact he.trans (congrArg (R).mkQ hd.symm)

section HighestLine

local instance : LieRingModule P.k T.V := LieRingModule.compLieHom T.V T.action
local instance : LieModule ℂ P.k T.V := LieModule.compLieHom T.V T.action

variable (n₀ b₀ : LieSubalgebra ℂ P.k)
  (hspan : n₀.toSubmodule ⊔ b₀.toSubmodule = ⊤)
  {J : Type*} (α : J → ℂ) (hα : ∀ j, 0 ≤ (α j).re)
  (hn₀ : n₀.toSubmodule ≤ ⨆ j, Q.compactGradingAction.eigenspace (-α j))
  (z : ℂ) (v : T.V) (hv : v ≠ 0)
  (hHv : T.action Q.compactGradingElement v = z • v)
  (hbv : ∀ Y ∈ b₀, ∃ c : ℂ, T.action Y v = c • v)

include hspan hα hn₀ hv hHv hbv

/-- Highest-line generation proves survival in the original rational
nilradical quotient without choosing a positive compact reference form. -/
theorem compactType_nilradicalProjection_highest_ne_zero
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
    (hT : T.IsIrreducible) : (R).mkQ v ≠ 0 := by
  letI : LieModule.IsIrreducible ℂ P.k T.V :=
    P.compactType_lieIrreducible_of_connected hC T hconn hT
  have hn : (Q.oppositeRadical.comap P.k.incl).toSubmodule ≤
      ⨆ w : {w : ℂ // w.re < 0}, Q.compactGradingAction.eigenspace (- -w.1) := by
    change Q.compactOppositeRadicalSubspace ≤ _
    rw [Q.compactOppositeRadicalSubspace_eq_gradingPart]
    refine iSup₂_le fun w hw ↦ le_iSup_of_le (⟨w, hw⟩ : {w : ℂ // w.re < 0}) ?_
    simp only [neg_neg]
    exact le_rfl
  have hs := highestEigenline_quotient_ne_zero n₀ b₀ hspan Q.compactGradingElement
    α hn₀ z v hv hHv hbv hα (Q.oppositeRadical.comap P.k.incl)
    (fun w : {w : ℂ // w.re < 0} ↦ -w.1)
    (fun w ↦ by simpa only [Complex.neg_re] using neg_pos.mpr w.property) hn
  exact (congrArg (fun S : Submodule ℂ T.V ↦ S.mkQ v ≠ 0)
    (Q.compactType_nilradicalRelations_eq hC hB T)).mpr hs

end HighestLine

/-- A surviving original compact highest vector has the same Cartan weight
and positive Levi annihilation in the actual nilradical quotient. -/
theorem compactType_nilradicalProjection_highest
    {D : CompactWeightData P} (C : BottomLayerCartan D Q) (ξ : C.Weight)
    (v : T.V) (hv : (R).mkQ v ≠ 0)
    (hcart : ∀ H : D.h, T.action (H : P.k) v = ξ H • v)
    (hpos : ∀ Y : positiveRootSubalgebra D.h D.positiveElement,
      T.action (Y : P.k) v = 0) :
    letI := cQT
    ∃ w : QT, w ≠ 0 ∧
      (∀ H : D.h, lieAction (B := B) (QT) (C.tangent H) w = ξ H • w) ∧
      ∀ Y : AlgebraicGroupLieAlgebra ℂ B,
        Q.ambientPair.inclusion Y ∈
          (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
            lieAction (B := B) (QT) Y w = 0 := by
  letI := cQT
  refine ⟨(R).mkQ v, hv, ?_, ?_⟩
  · intro H
    have ht : (Q.compactLieAtLeviGroup hC).inclusion (C.tangent H) = (H : P.k) := by
      apply Subtype.ext
      exact (DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) _).trans
        ((DFunLike.congr_fun Q.levi_inclusion _).symm.trans (C.tangent_eq H))
    have he := (congrArg (fun X ↦ T.action X v) ht).trans (hcart H)
    exact (Q.compactType_nilradicalProjection_differential hC hB T (C.tangent H) v).trans
      ((congrArg (R).mkQ he).trans ((R).mkQ.map_smul (ξ H) v))
  · intro Y hY
    obtain ⟨X, hX, he⟩ := hY
    have ht : (Q.compactLieAtLeviGroup hC).inclusion Y = X :=
      Subtype.ext ((DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) Y).trans he.symm)
    have hz := (congrArg (fun Z ↦ T.action Z v) ht).trans (hpos ⟨X, hX⟩)
    exact (Q.compactType_nilradicalProjection_differential hC hB T Y v).trans
      ((congrArg (R).mkQ hz).trans (R).mkQ.map_zero)

end ClassicalFPP.ProperThetaStableParabolic
