import ClassicalFPP.SectionFiveQuaternionicFirstEndSpectrum
import ClassicalFPP.SectionFiveQuaternionicFirstEndCore

/-! The compact tangent correction and the real noncompact decomposition
for the first quaternionic line. -/

noncomputable section
open LieAlgebra LieModule Matrix Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxRecDepth 2048
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
  quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient TauCeti.GeneralLinear.coordinateHopfAlgebra
universe u
variable (n m : ℕ)
local notation "s" => n + 1
local notation "L" => Fin m ⊕ (Fin 1 ⊕ Fin 1)
local notation "C" => Fin n ⊕ Fin n
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
private abbrev firstEndAmbientLie (r t : ℕ) := ℂ ⊗[ℝ] quaternionicSymplecticRealLie
  (signaturePlaneSign (Fin (r + t)) (Fin r))
private abbrev firstEndCanonicalFrame (r t : ℕ) :=
  LieEquiv.trans (quaternionicSymplecticComplexification
    (signaturePlaneSign (Fin (r + t)) (Fin r)) (signaturePlaneSign_square _ _))
    (quaternionicOrdinaryCanonicalLieEquiv r t)
local notation "g" => firstEndAmbientLie
local notation "Φ" => firstEndCanonicalFrame

private local instance (r t : ℕ) : AddCommMonoid
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommMonoid
private local instance (r t : ℕ) : AddCommGroup
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  (quaternionicSymplecticRealLie _).toSubmodule.addCommGroup
private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ (g r t) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin (r + t)) (Fin r)))

local notation "f" => quaternionicFirstEndLieHom n m

section NormalizedEnd

set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi
local notation "d₀" => quaternionicResidualRegularParameters s
local notation "d₁" => quaternionicResidualRegularParameters 1
local notation "q₁" => quaternionicResidualOrdinaryParabolic 1 m d₁
local notation "H₁" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 1 m ![1]
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d₀
local notation "Coord" => quaternionicResidualOrdinaryCompactCoordinates s m d₀
local notation "Coeff" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "χ" lam:max x:max => quaternionicResidualOrdinaryStandardParameters s m lam x
local notation "W" lam:max x:max => pairCharacterTwist (χ lam x) ((N).inflationFunctor.obj (Coeff lam))
local notation "S" lam:max x:max => quaternionicResidualOrdinaryStandardModule s m lam x
local notation "ev" lam:max x:max => (N).parameterEvaluation (P).preservesBracket (χ lam x) (Coeff lam)
private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : Module ℂ Coord := Algebra.toModule
private local instance : HopfAlgebra ℂ Coord := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m d₀).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m d₀

/-- The constructed comparison of the full original standard module
with end coinduction preserves the actual end compact action on every
original rational compact map. No compact-intertwining premise is added. -/
theorem quaternionicFirstEndToCoinduction_compact
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V]
    (lam : Weight s) (x : Fin s → ℝ)
    (j : letI := (S lam x).coaction; TauCeti.Comodule.Hom ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V (S lam x).V)
    (Y : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (1 + m) 1)) (v : V) :
    EnvelopingCoinduction.action q₁ (quaternionicFirstEndNormalizedInducingAction n m lam x)
        (quaternionicCompactOriginalTangentInclusion (1 + m) 1 Y)
        (quaternionicFirstEndToCoinduction n m lam x (j v)) =
      quaternionicFirstEndToCoinduction n m lam x
        (j (TauCeti.Comodule.coactComponent
          (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s)
            (quaternionicFirstEndCompactTangent n m Y)) v)) := by
  exact (quaternionicFirstEndToCoinduction_action n m lam x
    (quaternionicCompactOriginalTangentInclusion (1 + m) 1 Y) (j v)).symm.trans
      (congrArg (quaternionicFirstEndToCoinduction n m lam x)
        (quaternionicFirstEndCompactMap_intertwines n m (S lam x) j Y v))

/-- If the split bracket is the specified original compact tangent,
the spectral relation evaluates the action on an original rational
compact map using its differentiated compact action. -/
theorem quaternionicFirstEndEvaluation_compact_correction
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V]
    (lam : Weight s) (x : Fin s → ℝ)
    (j : letI := (S lam x).coaction; TauCeti.Comodule.Hom ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V (S lam x).V)
    (r : ℝ) (hr : 0 < r) (Y : g 1 m)
    (hY : ⁅H₁, ⁅H₁, Y⁆⁆ = (r : ℂ) ^ 2 • Y)
    (Z : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (1 + m) 1))
    (hZ : ⁅H₁, Y⁆ = quaternionicCompactOriginalTangentInclusion (1 + m) 1 Z) (v : V) :
    (r : ℂ) • (ev lam x) ((S lam x).action ((f) Y) (j v)) +
      (ev lam x) (j (TauCeti.Comodule.coactComponent
        (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s)
          (quaternionicFirstEndCompactTangent n m Z)) v)) = 0 := by
  have h := quaternionicFirstEndEvaluation_spectral_relation n m lam x r hr Y hY (j v)
  have hc : (ev lam x) ((S lam x).action ((f) ⁅H₁, Y⁆) (j v)) =
      (ev lam x) (j (TauCeti.Comodule.coactComponent
        (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s)
          (quaternionicFirstEndCompactTangent n m Z)) v)) :=
    (congrArg (fun X : g 1 m ↦ (ev lam x) ((S lam x).action ((f) X) (j v))) hZ).trans
      (congrArg (ev lam x) (quaternionicFirstEndCompactMap_intertwines n m (S lam x) j Z v))
  exact (congrArg
    (fun w : (quaternionicResidualOrdinarySymmetricCoefficient s m lam).V ↦
      (r : ℂ) • (ev lam x) ((S lam x).action ((f) Y) (j v)) + w) hc).symm.trans h

/-- The compact correction for an original real noncompact split-root
component is constructed from the original Cartan pair. -/
theorem quaternionicFirstEndEvaluation_exists_real_compact_correction
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V]
    (lam : Weight s) (x : Fin s → ℝ)
    (j : letI := (S lam x).coaction; TauCeti.Comodule.Hom ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V (S lam x).V)
    (r : ℝ) (hr : 0 < r)
    (Y : quaternionicSymplecticRealLie (signaturePlaneSign (Fin (1 + m)) (Fin 1)))
    (hθ : quaternionicSymplecticCartan (signaturePlaneSign (Fin (1 + m)) (Fin 1))
      (signaturePlaneSign_square (Fin (1 + m)) (Fin 1)) Y = -Y)
    (hY : ⁅H₁, ⁅H₁, (1 : ℂ) ⊗ₜ[ℝ] Y⁆⁆ = (r : ℂ) ^ 2 • ((1 : ℂ) ⊗ₜ[ℝ] Y)) (v : V) :
    ∃ Z : AlgebraicGroupLieAlgebra ℂ
        (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (1 + m) 1),
      ⁅H₁, (1 : ℂ) ⊗ₜ[ℝ] Y⁆ = quaternionicCompactOriginalTangentInclusion (1 + m) 1 Z ∧
      (r : ℂ) • (ev lam x) ((S lam x).action ((f) ((1 : ℂ) ⊗ₜ[ℝ] Y)) (j v)) +
        (ev lam x) (j (TauCeti.Comodule.coactComponent
          (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s)
            (quaternionicFirstEndCompactTangent n m Z)) v)) = 0 := by
  let hex := quaternionicFirstEndCompactBracket_exists m Y hθ
  let Z := Classical.choose hex
  have hZ := Classical.choose_spec hex
  exact ⟨Z, hZ, quaternionicFirstEndEvaluation_compact_correction n m lam x j r hr
    ((1 : ℂ) ⊗ₜ[ℝ] Y) hY Z hZ v⟩

/-- The original normalized end action in every real noncompact direction
is determined by its zero-grade inducing action and its constructed compact
correction. The positive-radical summand contributes zero by the existing
ordinary-induction evaluation identity. -/
theorem quaternionicFirstEndEvaluation_real_noncompact_decomposition
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V]
    (lam : Weight s) (x : Fin s → ℝ)
    (j : letI := (S lam x).coaction; TauCeti.Comodule.Hom ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) V (S lam x).V)
    (Y : quaternionicSymplecticRealLie (signaturePlaneSign (Fin (1 + m)) (Fin 1)))
    (hθ : quaternionicSymplecticCartan (signaturePlaneSign (Fin (1 + m)) (Fin 1))
      (signaturePlaneSign_square (Fin (1 + m)) (Fin 1)) Y = -Y) :
    ∃ (Q : q₁)
      (K : AlgebraicGroupLieAlgebra ℂ
        (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (1 + m) 1)),
      ⁅H₁, Q.val⁆ = 0 ∧ ∀ v : V,
        (ev lam x) ((S lam x).action ((f) ((1 : ℂ) ⊗ₜ[ℝ] Y)) (j v)) =
          quaternionicFirstEndNormalizedInducingAction n m lam x Q ((ev lam x) (j v)) -
            (ev lam x) (j (TauCeti.Comodule.coactComponent
              (tangentFunctional (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s)
                (quaternionicFirstEndCompactTangent n m K)) v)) := by
  have linear_eval {sourceSpace codomainSpace : Type} [AddCommGroup sourceSpace] [Module ℂ sourceSpace]
      [AddCommGroup codomainSpace] [Module ℂ codomainSpace] («A» : sourceSpace →ₗ[ℂ] codomainSpace)
      {«y» «q» «k» «u» : sourceSpace} {«b» «c» : codomainSpace} (hy : «y» = «q» - «k» + «u»)
      (hq : «A» «q» = «b») (hk : «A» «k» = «c») (hu : «A» «u» = 0) : «A» «y» = «b» - «c» := by
    rw [hy, map_add, map_sub, hq, hk, hu, add_zero]
  refine Exists.elim (quaternionicFirstEnd_real_noncompact_decomposition m Y hθ) ?_
  intro Q hK
  refine Exists.elim hK ?_
  intro K hU
  refine Exists.elim hU ?_
  intro U h
  have hQ := h.1
  have hY := h.2
  refine ⟨Q, K, hQ, fun v ↦ ?_⟩
  let qU : q₁ := ⟨U.val, quaternionicResidualOrdinaryRadical_le_parabolic 1 m d₁ U.property⟩
  have heQ := quaternionicFirstEndEvaluation_parabolic n m lam x Q (j v)
  have heU := (quaternionicFirstEndEvaluation_parabolic n m lam x qU (j v)).trans
    (quaternionicFirstEndNormalizedInducingAction_radical n m lam x qU U.property
      ((ev lam x) (j v)))
  have heK := congrArg (ev lam x)
    (quaternionicFirstEndCompactMap_intertwines n m (S lam x) j K v)
  exact linear_eval ((ev lam x).comp
    (((S lam x).action.comp (f)).toLinearMap.flip (j v))) hY heQ heK heU


end NormalizedEnd


section OriginalEndRadical

local notation "d" => quaternionicResidualRegularParameters 1
local notation "ε" => signaturePlaneSign (Fin (1 + m)) (Fin 1)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair (1 + m) 1
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates 1 m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData 1 m d
local notation "Coeff" k => quaternionicResidualOrdinarySymmetricCoefficient 1 m ![k]
local notation "χ" k:max x:max => quaternionicResidualOrdinaryStandardParameters 1 m ![k] ![x]
local notation "W" k:max x:max => pairCharacterTwist (χ k x) ((N).inflationFunctor.obj (Coeff k))
local notation "S" k:max x:max => quaternionicResidualOrdinaryStandardModule 1 m ![k] ![x]
local notation "E" k:max x:max => (N).parameterEvaluation (P).preservesBracket (χ k x) (Coeff k)
local notation "H" => quaternionicResidualOrdinarySplitParabolicElement 1 m ![1]

private local instance endRadicalCoordinateCommRing : CommRing B := inferInstance
private local instance endRadicalCoordinateAlgebra : Algebra ℂ B := inferInstance
private local instance endRadicalCoordinateModule : Module ℂ B := Algebra.toModule
private local instance endRadicalCoordinateHopf : HopfAlgebra ℂ B := inferInstance

/-- The original normalized end coefficient is trivial on the entire
actual positive radical, by the all-rank character and projection theorem. -/
theorem quaternionicEndOriginalNormalizedFibre_radical (k : ℕ) (x : ℝ)
    (X : (N).parabolicData.parabolic)
    (hX : X.val ∈ quaternionicResidualOrdinaryRadical 1 m d) (z : (W k x).V) :
    (W k x).action X z = 0 :=
  quaternionicResidualOrdinaryNormalizedFibre_radical_zero 1 m d (Coeff k) (χ k x) X hX z

/-- Positive-radical evaluation is zero on the same original end
standard module, by the existing induction counit identity. -/
theorem quaternionicEndOriginalStandardEvaluation_radical (k : ℕ) (x : ℝ)
    (X : (N).parabolicData.parabolic)
    (hX : X.val ∈ quaternionicResidualOrdinaryRadical 1 m d) (w : (S k x).V) :
    (E k x) ((S k x).action X.val w) = 0 :=
  quaternionicResidualOrdinaryNormalizedEvaluation_radical_zero 1 m d (Coeff k) (χ k x) X hX w

end OriginalEndRadical

end ClassicalFPP.SectionFive
