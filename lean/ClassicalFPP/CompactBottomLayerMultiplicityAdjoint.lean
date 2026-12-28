import ClassicalFPP.CompactCoefficientInvariance
import ClassicalFPP.CompactBottomLayerMultiplicityForm
import ClassicalFPP.RationalHermitianAdjoint
import ClassicalFPP.SimpleRationalTrace

noncomputable section

set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem positiveOfMultiplicityFactorization
    {V₁ W₁ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [Nontrivial V₁] [AddCommGroup W₁] [Module ℂ W₁]
    (H : V₁ →ₗ⋆[ℂ] V₁ →ₗ[ℂ] ℂ) (hsH : H.IsSymm)
    (hH : ∀ v, v ≠ 0 → 0 < (H v v).re)
    (K : W₁ →ₗ⋆[ℂ] W₁ →ₗ[ℂ] ℂ) (hK : ∀ w, w ≠ 0 → 0 < (K w w).re)
    (F : V₁ →ₗ[ℂ] W₁) (hF : F ≠ 0) (z : ℂ)
    (hfactor : ∀ v w, K (F v) (F w) = (z / (Module.finrank ℂ V₁ : ℂ)) * H v w) :
    0 < z.re := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, F v ≠ 0 := by
    by_contra! h
    exact hF (LinearMap.ext h)
  have hv0 : v ≠ 0 := fun h ↦ hv (by rw [h, map_zero])
  have hi : (H v v).im = 0 := Complex.conj_eq_iff_im.mp (hsH.eq v v)
  have h := congrArg Complex.re (hfactor v v)
  simp only [Complex.mul_re, Complex.div_natCast_re, hi, mul_zero, sub_zero] at h
  have hp : 0 < z.re / (Module.finrank ℂ V₁ : ℝ) * (H v v).re := by
    rw [← h]
    exact hK (F v) hv
  have hd : 0 < (Module.finrank ℂ V₁ : ℝ) :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := ℂ) (M := V₁))
  exact (div_pos_iff_of_pos_right hd).mp ((mul_pos_iff_of_pos_right (hH v hv0)).mp hp)


universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (Z : Representations.{u} Q.leviPair)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (hreal : P.AdjointDefinedOverReal)
  (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
  (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation hreal))

local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local notation "cQT" => Q.compactOppositeNilradicalCoinvariantCoaction hC hB (OT)
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hC hB Z
local notation "cU" => Q.compactOppositeDeterminantLeviCoaction hC hB Z
local notation "γK" => P.compactLiePairConjugation hC hreal
local notation "γ" => Q.compactLieAtLeviGroupConjugation hC hreal
local notation "bS" => Q.compactBottomLayerCoefficientSourceForm hC hB hreal Z φ bZ

local instance multiplicityAdjointTypeFinite : FiniteDimensional ℂ (OT).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance multiplicityAdjointQuotientAddCommGroup : AddCommGroup (QT) :=
  Submodule.Quotient.addCommGroup _
local instance multiplicityAdjointSourceAddCommGroup : AddCommGroup (U) :=
  TensorProduct.addCommGroup
local instance multiplicityAdjointQuotientCoaction : TauCeti.Comodule ℂ B (QT) := cQT
local instance multiplicityAdjointSourceCoaction : TauCeti.Comodule ℂ B (U) := cU
local notation "M" => Hom ℂ B (QT) (U)

/-- The adjoint on the ACTUAL nilradical quotient is rationally equivariant
for the original coordinate conjugation and original coefficient form. -/
theorem compactBottomLayerLeviMultiplicityAdjoint_colinear
    (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (m : M) (A : (U) →ₗ[ℂ] (QT))
    (hA : ∀ q a, Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos q (A a) =
      (bS) (m.toLinearMap q) a) :
    A.rTensor B ∘ₗ (cU).coact = (cQT).coact ∘ₗ A := by
  have hn : (Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos).Nondegenerate := by
    unfold compactBottomLayerQuotientReferenceForm
    exact nondegenerate_of_diagonal_positive _
      (hermitianQuotientForm_positive bT.toForm _ _ hpos)
  exact hermitianAdjoint_colinear (γ).coordinate hB (cQT) (cU)
    (Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos) hn.2 (bS)
    (Q.compactBottomLayerQuotientReferenceForm_compactInvariant hC hB T hreal bT hpos)
    (Q.compactBottomLayerCoefficientSourceForm_atPoint hC hB hreal Z φ bZ) m A hA

/-- The adjoint already used by the multiplicity trace form, as an actual rational Levi morphism. -/
def compactBottomLayerLeviMultiplicityAdjointHom
    (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re) (m : M) :
    Hom ℂ B (U) (QT) := by
  let data := Q.compactBottomLayerLeviMultiplicityAdjoint_exists hC hB Z T hreal φ bZ bT hpos m
  exact ⟨data.choose, Q.compactBottomLayerLeviMultiplicityAdjoint_colinear
    hC hB Z T hreal φ bZ bT hpos m data.choose data.choose_spec⟩

theorem compactBottomLayerLeviMultiplicityAdjointHom_evaluation
    (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re) (m : M) (q : QT) (a : U) :
    Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos q
        ((Q.compactBottomLayerLeviMultiplicityAdjointHom hC hB Z T hreal φ bZ bT hpos m).toLinearMap a) =
      (bS) (m.toLinearMap q) a :=
  (Q.compactBottomLayerLeviMultiplicityAdjoint_exists hC hB Z T hreal φ bZ bT hpos m).choose_spec q a

/-- If the actual nilradical quotient is simple, its original coefficient
pairing is exactly its multiplicity form divided by the quotient dimension.
Simplicity of that quotient is an explicit prerequisite, not an admitted conclusion. -/
theorem compactBottomLayerLeviMultiplicityForm_pairing
    (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (hs : Nontrivial (QT) ∧ ∀ S : TauCeti.Subcomodule ℂ B (QT), S = ⊥ ∨ S = ⊤)
    (m n : M) (q r : QT) :
    (bS) (m.toLinearMap q) (n.toLinearMap r) =
      (Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hpos m n /
        (Module.finrank ℂ (QT) : ℂ)) *
          Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos q r := by
  let A : Hom ℂ B (U) (QT) :=
    Q.compactBottomLayerLeviMultiplicityAdjointHom hC hB Z T hreal φ bZ bT hpos m
  have hA := Q.compactBottomLayerLeviMultiplicityAdjointHom_evaluation hC hB Z T hreal φ bZ bT hpos m
  have htrace := Q.compactBottomLayerLeviMultiplicityForm_eq_trace hC hB Z T hreal φ bZ bT hpos
    m n A.toLinearMap hA
  have hfactor := simple_multiplicity_pairing_eq_trace hB hs
    (Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos) (bS) m n A hA q r
  exact hfactor.trans (congrArg (fun z : ℂ ↦ z / (Module.finrank ℂ (QT) : ℂ) *
    Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos q r) htrace.symm)

/-- A positive inducing form gives a positive form on the actual Levi
multiplicity space once simplicity of the actual nilradical quotient is established. -/
theorem compactBottomLayerLeviMultiplicityForm_positive
    (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (hs : Nontrivial (QT) ∧ ∀ S : TauCeti.Subcomodule ℂ B (QT), S = ⊥ ∨ S = ⊤)
    (hbZ : ∀ z : Z.V, z ≠ 0 → 0 < (bZ.toForm z z).re) (m : M) (hm : m ≠ 0) :
    0 < (Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hpos m m).re := by
  letI : Nontrivial (QT) := hs.1
  have hsQ : (Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos).IsSymm := by
    unfold compactBottomLayerQuotientReferenceForm
    exact hermitianQuotientForm_symm bT.toForm _ _ bT.hermitian
  have hpQ : ∀ q : QT, q ≠ 0 →
      0 < (Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos q q).re := by
    unfold compactBottomLayerQuotientReferenceForm
    exact hermitianQuotientForm_positive bT.toForm _ _ hpos
  have hm' : m.toLinearMap ≠ 0 := fun h ↦ hm (Hom.toLinearMap_injective h)
  exact positiveOfMultiplicityFactorization
    (Q.compactBottomLayerQuotientReferenceForm hC hB T hreal bT hpos) hsQ hpQ (bS)
    ((Q.compactBottomLayerCoefficientSourceForm_positive_iff hC hB hreal Z φ bZ).mpr hbZ)
    m.toLinearMap hm' (Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hpos m m)
    (Q.compactBottomLayerLeviMultiplicityForm_pairing hC hB Z T hreal φ bZ bT hpos hs m m)

/-- Positivity of the inducing form makes the actual Levi multiplicity form
nondegenerate on every compact type with simple nilradical coinvariants. -/
theorem compactBottomLayerLeviMultiplicityForm_nondegenerate
    (bT : T.InvariantHermitianForm (γK))
    (hpos : ∀ t : T.V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (hs : Nontrivial (QT) ∧ ∀ S : TauCeti.Subcomodule ℂ B (QT), S = ⊥ ∨ S = ⊤)
    (hbZ : ∀ z : Z.V, z ≠ 0 → 0 < (bZ.toForm z z).re) :
    (Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hpos).Nondegenerate := by
  letI : AddCommGroup (M) := Module.addCommMonoidToAddCommGroup ℂ
  exact nondegenerate_of_diagonal_positive
    (Q.compactBottomLayerLeviMultiplicityForm hC hB Z T hreal φ bZ bT hpos)
    (Q.compactBottomLayerLeviMultiplicityForm_positive hC hB Z T hreal φ bZ bT
      hpos hs hbZ)

end ClassicalFPP.ProperThetaStableParabolic
