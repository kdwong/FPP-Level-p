import ClassicalFPP.CompactLeviUntwistedContraction
import ClassicalFPP.CompactLeviConjugateQuotient
import ClassicalFPP.CompactRelativeChainMap
import ClassicalFPP.CompactRelativeTermNaturality
import ClassicalFPP.HomAlongCoaction

noncomputable section

set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction
open ClassicalFPP.LieCochain
open scoped TensorProduct ComplexConjugate BigOperators

namespace ClassicalFPP.ProperThetaStableParabolic

open private determinant_coaction from ClassicalFPP.CompactRelativeTermNaturality

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "M" => Q.compactLieAtLeviGroup hC
local notation "HP" => Q.compactLeviTangentPair hC hB
local notation "H" => Q.compactLeviTangent hC
local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "O" => Q.compactOppositeParabolicPair hC hB
local notation "N" => Q.compactOppositeNilradical
local notation "C" => P.k.comap Q.u.incl
local notation "W" => P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)
local notation "hM" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hH" => Q.compactLeviTangentPair_full hC hB
local notation "hO" => Q.compactOppositeParabolicPair_adjoint hC hB
local notation "cN" => Q.compactOppositeRadicalCoaction hC hB
local notation "cW" => quotientAdjointComodule (H) (M) (HP) (hi) hB
local notation "jN" => LinearMap.comp (LinearEquiv.toLinearMap (Q.compactLeviQuotientSplit hC))
  (LinearMap.inr ℂ (C) (N))

private def averagingCompactQuotientHom :
    letI := (M).adjoint; letI := cW
    Hom ℂ B P.k (W) := by
  letI := (M).adjoint; letI := cW
  refine ⟨(H).toSubmodule.mkQ, colinear_of_algebraicPoints hB _ ?_⟩
  intro p x
  exact (atPoint_quotientAdjoint (H) (M) (HP) (hi) hB p x).symm

/-- The original nilradical inclusion in the actual relative quotient,
as a rational compact Levi morphism. -/
def compactOppositeNilradicalQuotientHom :
    letI : TauCeti.Comodule ℂ B (N) := cN; letI := cW
    Hom ℂ B (N) (W) := by
  letI := (O).adjoint; letI := (M).adjoint
  letI : TauCeti.Comodule ℂ B (N) := cN; letI := cW
  let a : Hom ℂ B (N) (J) :=
    TauCeti.Subcomodule.subtype (Q.compactOppositeRadicalSubcomodule hC hB)
  let b : Hom ℂ B (J) P.k := ⟨(J).incl.toLinearMap, hO⟩
  exact (Q.averagingCompactQuotientHom hC hB).comp (b.comp a)

/-- Its underlying linear map is exactly the opposite summand already
used in the normalized determinant contraction. -/
theorem compactOppositeNilradicalQuotientHom_toLinearMap :
    letI : TauCeti.Comodule ℂ B (N) := cN; letI := cW
    (Q.compactOppositeNilradicalQuotientHom hC hB).toLinearMap = (jN) := by
  letI : TauCeti.Comodule ℂ B (N) := cN; letI := cW
  change (H).toSubmodule.mkQ.comp ((J).incl.toLinearMap.comp (N).incl.toLinearMap) = (jN)
  exact Q.compactOppositeNilradical_quotient_inclusion hC

variable (Z : Representations.{u} Q.leviPair)

local notation "VZ" => Q.compactOppositeLeviCoefficient hC hB Z
local notation "I" => Q.compactOppositeInducedPair hC Z hB
local notation "UM" => StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z)

private def averagingBottomLayerRealization : (I) ≅ (UM) :=
  Classical.choose (Q.exists_compactOppositeInducedPair_iso hC Z hB)

local notation "EU" => Q.averagingBottomLayerRealization hC hB Z

/-- The actual inducing-generator map into the compact submodule defining
the bottom layer, with its original rational compact Levi coaction. -/
def compactBottomLayerGeneratorComoduleHom :
    letI := (VZ).coaction; letI := (UM).coaction
    Hom ℂ B (VZ).V (UM).V := by
  letI := (VZ).coaction; letI := (I).coaction; letI := (UM).coaction
  let j : Hom ℂ B (VZ).V (I).V :=
    ⟨compactLieInducedGenerator (J) (VZ).action, by
      change _ = (I).coact.comp _
      unfold Representations.coact compactOppositeInducedPair
      rw [pairModule_coaction]
      exact generator_rational (J) (VZ).action (M).adjoint (hM) (O).adjoint (VZ).coaction
        (hO) (inducing_covariance (J) (O) (VZ))⟩
  exact (toComoduleHom (morphism_intertwines (EU).hom)).comp j

theorem compactBottomLayerGeneratorComoduleHom_apply (z : (VZ).V) :
    Q.compactBottomLayerGeneratorComoduleHom hC hB Z z =
      linearMap (EU).hom (compactLieInducedGenerator (J) (VZ).action z) := rfl

variable (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (Y₀ : Representations.{u} (Q.compactLieAtLeviGroup hC))
  (bX : StableSubmodule.asGK (Q.oppositeInducedCompactSubmodule hC Z) ⟶ Y₀)

local instance averagingRestrictedFinite :
    FiniteDimensional ℂ (restrictCompact (Q.compactLiePairRestriction hC) T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "TD" => finiteDualModule hB (restrictCompact (Q.compactLiePairRestriction hC) T)
local notation "TO" => CategoryTheory.Functor.obj
  (restrictLieFunctor (LieSubalgebra.incl (J)) (Q.compactOppositeParabolicPair_inclusion hC hB) (hO)) (TD)
local notation "CY" => Q.compactOppositeMultiplicityCoefficient hC hB T Z
local notation "YX" => tensorProduct Y₀ (TD) hB

private def averagingCoefficientHom :
    letI := (CY).coaction; letI := (YX).coaction
    Hom ℂ B (CY).V (YX).V := by
  letI : TauCeti.Comodule ℂ B (VZ).V := (VZ).coaction
  letI : TauCeti.Comodule ℂ B (UM).V := (UM).coaction
  letI : TauCeti.Comodule ℂ B Y₀.V := Y₀.coaction
  letI : TauCeti.Comodule ℂ B (TD).V := (TD).coaction
  letI : TauCeti.Comodule ℂ B (TO).V := (TO).coaction
  let f : Hom ℂ B (VZ).V Y₀.V :=
    (toComoduleHom (morphism_intertwines bX)).comp
      (Q.compactBottomLayerGeneratorComoduleHom hC hB Z)
  let i : Hom ℂ B (TO).V (TD).V := ⟨LinearMap.id, by
    rw [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
    exact restrictLieFunctor_coact (LieSubalgebra.incl (J))
      (Q.compactOppositeParabolicPair_inclusion hC hB) (hO) (TD)⟩
  exact homAlongCoaction (tensorProduct_coaction (VZ) (TO) hB).symm
    (tensorProduct_coaction Y₀ (TD) hB).symm (Hom.tensorMap f i)

private theorem averagingCoefficientHom_tmul (z : (VZ).V) (t₀ : (TD).V) :
    Q.averagingCoefficientHom hC hB Z T Y₀ bX (z ⊗ₜ[ℂ] t₀) =
      linearMap bX (linearMap (EU).hom (compactLieInducedGenerator (J) (VZ).action z)) ⊗ₜ[ℂ] t₀ := rfl

variable {ι : Type u} [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))
  (ε : Module.Dual ℂ
    (⋀[ℂ]^(Module.finrank ℂ (P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC)))
      (P.k ⧸ LieSubalgebra.toSubmodule (Q.compactLeviTangent hC))) ≃ₗ[ℂ] ℂ)

local notation "tr" => trace_quotientAdjoint_eq_zero_of_normalizedIntegral (H) (M) (HP)
  (hM) (hi) hB (hinc) (hder) (hH) (CompactHecke.localUnit D hD (Singleton.singleton i₀))
  (CompactHecke.integralAtTrivial_left D hD i₀ h₀)
  (CompactHecke.integralAtTrivial_one D hD i₀ h₀) P.trace_ad_k
local notation "uY" => Q.compactLeviDeterminantUntwist hC hB (tr) (YX) ε
local notation "cD" => determinantCoefficientComodule (cW) (Representations.coaction (YX)) hB (Module.finrank ℂ (W))
local notation "Yt" => Module.Dual ℂ (⋀[ℂ]^(Module.finrank ℂ (W)) (W)) ⊗[ℂ] (Langlands.HarishChandra.GK.V (YX))

private def averagingUntwistedCoefficientHom :
    letI := (CY).coaction; letI := cD
    Hom ℂ B (CY).V (Yt) := by
  letI := (CY).coaction; letI := (YX).coaction; letI := cD
  let v : Hom ℂ B (YX).V (Yt) :=
    homAlongCoaction (rfl : (YX).coaction = (YX).coaction)
      (determinant_coaction (H) (M) (HP) (hM) (hi) hB (hinc) (hder) (tr) (YX))
      (toComoduleHom (morphism_intertwines (uY).inv))
  exact v.comp (Q.averagingCoefficientHom hC hB Z T Y₀ bX)

/-- The actual nilradical representative before taking compact coinvariants,
applying the prescribed coefficient morphism and inverse determinant untwisting.
It is a rational morphism, so the algebraic average may be transferred to its source. -/
def compactBottomLayerAbsoluteDualityHom (n : ℕ) :
    letI := rationalChainComodule (cN) (CY).coaction n
    letI := rationalChainComodule (cW) (cD) n
    Hom ℂ B (Chains (N) (CY).V n) (Chains (W) (Yt) n) :=
  exteriorChainComoduleHom (cN) (cW) (CY).coaction (cD) hB
    (Q.compactOppositeNilradicalQuotientHom hC hB)
    (Q.averagingUntwistedCoefficientHom hC hB Z T Y₀ bX D hD i₀ h₀ ε) n

local notation "F" => Q.compactBottomLayerAbsoluteDualityHom hC hB Z T Y₀ bX D hD i₀ h₀ ε

/-- The original exterior, inducing-generator and contragredient factors
are retained, with precisely the prescribed inverse determinant volume. -/
theorem compactBottomLayerAbsoluteDualityHom_tmul
    (n : ℕ) (w : ⋀[ℂ]^n (N)) (z : (VZ).V) (t₀ : (TD).V) :
    (F n) (w ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] t₀)) =
      exteriorPower.map n (jN) w ⊗ₜ[ℂ]
        (ε.symm 1 ⊗ₜ[ℂ]
          (linearMap bX (linearMap (EU).hom (compactLieInducedGenerator (J) (VZ).action z)) ⊗ₜ[ℂ] t₀)) := by
  letI : TauCeti.Comodule ℂ B (N) := cN
  letI : TauCeti.Comodule ℂ B (W) := cW
  letI : TauCeti.Comodule ℂ B (CY).V := (CY).coaction
  letI : TauCeti.Comodule ℂ B (YX).V := (YX).coaction
  letI : TauCeti.Comodule ℂ B (Yt) := cD
  change exteriorChainMap (Q.compactOppositeNilradicalQuotientHom hC hB).toLinearMap
    (linearMap (uY).inv ∘ₗ (Q.averagingCoefficientHom hC hB Z T Y₀ bX).toLinearMap) n
      (w ⊗ₜ[ℂ] (z ⊗ₜ[ℂ] t₀)) = _
  simp only [exteriorChainMap, TensorProduct.map_tmul, LinearMap.comp_apply,
    Q.compactOppositeNilradicalQuotientHom_toLinearMap hC hB,
    Q.averagingCoefficientHom_tmul hC hB Z T Y₀ bX,
    Q.compactLeviDeterminantUntwist_inv_apply hC hB D hD i₀ h₀ (YX) ε]
  rfl

/-- The normalized algebraic average commutes with the actual coefficient
and exterior transfer, without any assumption on individual summands. -/
theorem compactBottomLayerAbsoluteDualityHom_average (n : ℕ) (z : Chains (N) (CY).V n) :
    letI := rationalChainComodule (cN) (CY).coaction n
    letI := rationalChainComodule (cW) (cD) n
    (F n) (CompactHecke.averageAtTrivial D hD i₀ z) =
      CompactHecke.averageAtTrivial D hD i₀ ((F n) z) := by
  letI := rationalChainComodule (cN) (CY).coaction n
  letI := rationalChainComodule (cW) (cD) n
  exact @CompactHecke.map_averageAtTrivial B ι _ _ _ D hD i₀
    (Chains (N) (CY).V n) _ _ (rationalChainComodule (cN) (CY).coaction n)
    (Chains (W) (Yt) n) _ _ (rationalChainComodule (cW) (cD) n) (F n) z

/-- The entire averaged expression in the actual coefficient-duality
cocycle is the image of the averaged original nilradical coefficient sum. -/
theorem compactBottomLayerAbsoluteDualityHom_average_sum
    {α : Type*} (s : Finset α) (n : ℕ) (w : α → ⋀[ℂ]^n (N))
    (z : α → (VZ).V) (t₀ : α → (TD).V) :
    letI := rationalChainComodule (cN) (CY).coaction n
    letI := rationalChainComodule (cW) (cD) n
    CompactHecke.averageAtTrivial (V := Chains (W) (Yt) n) D hD i₀
      (∑ a ∈ s, exteriorPower.map n (jN) (w a) ⊗ₜ[ℂ]
        (ε.symm 1 ⊗ₜ[ℂ]
          (linearMap bX (linearMap (EU).hom (compactLieInducedGenerator (J) (VZ).action (z a))) ⊗ₜ[ℂ] t₀ a))) =
      (F n) (CompactHecke.averageAtTrivial (V := Chains (N) (CY).V n) D hD i₀
        (∑ a ∈ s, w a ⊗ₜ[ℂ] (z a ⊗ₜ[ℂ] t₀ a))) := by
  letI := rationalChainComodule (cN) (CY).coaction n
  letI := rationalChainComodule (cW) (cD) n
  have hf : (F n) (∑ a ∈ s, w a ⊗ₜ[ℂ] (z a ⊗ₜ[ℂ] t₀ a)) =
      ∑ a ∈ s, exteriorPower.map n (jN) (w a) ⊗ₜ[ℂ]
        (ε.symm 1 ⊗ₜ[ℂ]
          (linearMap bX (linearMap (EU).hom (compactLieInducedGenerator (J) (VZ).action (z a))) ⊗ₜ[ℂ] t₀ a)) := by
    simp only [map_sum, Q.compactBottomLayerAbsoluteDualityHom_tmul hC hB Z T Y₀ bX D hD i₀ h₀ ε]
  exact (congrArg (CompactHecke.averageAtTrivial (V := Chains (W) (Yt) n) D hD i₀) hf.symm).trans
    (Q.compactBottomLayerAbsoluteDualityHom_average hC hB Z T Y₀ bX D hD i₀ h₀ ε n _).symm

end ClassicalFPP.ProperThetaStableParabolic
