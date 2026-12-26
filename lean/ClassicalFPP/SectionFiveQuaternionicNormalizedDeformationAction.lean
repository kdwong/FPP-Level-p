import ClassicalFPP.SectionFiveQuaternionicNormalizedEvaluation
import ClassicalFPP.SectionFiveQuaternionicDeformationCompactPicture
import ClassicalFPP.SectionFiveQuaternionicNormalizedMovingTrace
import ClassicalFPP.SectionFiveQuaternionicDeformationLeviCharacter
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCoefficientInduction
import ClassicalFPP.OrdinaryInductionEvaluation
import ClassicalFPP.OrdinaryInductionAffineAction
import ClassicalFPP.OrdinaryCompactFixedFibre

/-! The actual normalized quaternionic induced action on the full ambient Lie algebra. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open TauCeti.Comodule ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 75000
set_option maxRecDepth 768
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] TauCeti.GeneralLinear.coordinateHopfAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinarySymmetricCoefficient
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

variable {s m : ℕ} {lam : Fin s → ℕ}
local notation "d" => quaternionicResidualRegularParameters s
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "A" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
local notation "Z" => quaternionicResidualOrdinarySymmetricCoefficient s m
local notation "χ" => quaternionicResidualOrdinaryStandardParameters s m lam
local notation "ψ" => quaternionicResidualOrdinaryLeviParameters s m lam
local notation "S" x => (((N).parameterFunctor (χ x) (P).preservesBracket).obj (Z lam))

private local instance : AddCommMonoid (quaternionicSymplecticRealLie ε) :=
  (quaternionicSymplecticRealLie ε).toSubmodule.addCommMonoid
private local instance : AddCommGroup (quaternionicSymplecticRealLie ε) :=
  (quaternionicSymplecticRealLie ε).toSubmodule.addCommGroup
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ g :=
  isKilling_complexification (L := quaternionicSymplecticRealLie ε)
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance sourceCoordinateCommRing : CommRing A := inferInstance
private local instance sourceCoordinateAlgebra : Algebra ℂ A := inferInstance
private local instance sourceCoordinateModule : Module ℂ A := Algebra.toModule
private local instance sourceCoordinateHopf : HopfAlgebra ℂ A := inferInstance

namespace QuaternionicDeformationParameters

variable (D : QuaternionicDeformationParameters s m lam)

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 400000 in
set_option diagnostics true in
/-- The actual original standard modules admit a common rational compact
realization on which their infinitesimal actions are affine. The compact
identifications, their original evaluation identities, and the transported
Lie actions are constructed. The parameter zero has the original exponents. -/
theorem exists_normalizedStandardAffineCompactFamily :
    ∃ E : ∀ v : ℝ, (S (D.exponentsAt 0)).V ≃ₗ[ℂ] (S (D.exponentsAt v)).V,
      (∀ v, (E v).toLinearMap.rTensor A ∘ₗ (S (D.exponentsAt 0)).coact =
        (S (D.exponentsAt v)).coact ∘ₗ (E v).toLinearMap) ∧
      (∀ v u, (N).parameterEvaluation (P).preservesBracket
          (χ (D.exponentsAt v)) (Z lam) (E v u) =
        (N).parameterEvaluation (P).preservesBracket
          (χ (D.exponentsAt 0)) (Z lam) u) ∧
      ∃ π : ℝ → g →ₗ⁅ℂ⁆ Module.End ℂ (S (D.exponentsAt 0)).V,
        (∀ v X u, E v (π v X u) = (S (D.exponentsAt v)).action X (E v u)) ∧
        (∀ v X u, π v X u = π 0 X u + (v : ℂ) • (π 1 X u - π 0 X u)) ∧
        ∀ v X u, (N).parameterEvaluation (P).preservesBracket
            (χ (D.exponentsAt 0)) (Z lam) (π v X u - π 0 X u) =
          ((v : ℂ) * quaternionicMovingBlockTrace m D.moving X) •
            (N).parameterEvaluation (P).preservesBracket
              (χ (D.exponentsAt 0)) (Z lam) u := by
  classical
  have hgeneral
      {C₀ C₁ 𝔥 𝔩 : Type} [CommRing C₀] [HopfAlgebra ℂ C₀]
      [CommRing C₁] [HopfAlgebra ℂ C₁]
      [LieRing 𝔥] [LieAlgebra ℂ 𝔥] [LieRing 𝔩] [LieAlgebra ℂ 𝔩]
      {P₀ : PairCoordinates C₀ 𝔥} {L₀ : PairCoordinates C₁ 𝔩}
      (N₀ : OrdinaryInduction.NormalizedData P₀ L₀)
      (hP₀ : EnvelopingCoaction.PreservesBracket P₀.adjoint)
      (Z₀ : GKModule.{0} L₀)
      (c : ℝ → PairCharacter N₀.parabolicData.parabolicPair)
      (z : Module.Dual ℂ 𝔥)
      (hsp : N₀.parabolicData.parabolic.toSubmodule ⊔ P₀.inclusion.range.toSubmodule = ⊤)
      (hz : ∀ T : AlgebraicGroupLieAlgebra ℂ C₀, z (P₀.inclusion T) = 0)
      (hc : ∀ (v : ℝ) (Y : N₀.parabolicData.parabolic),
        (c v).differential Y - (c 0).differential Y = (v : ℂ) * z Y.val)
      (hA : AlgebraicPointsSeparate C₀)
      (hce : ∀ v : ℝ,
        let := ((N₀.parameterFunctor (c 0) hP₀).obj Z₀).coaction
        let := ((N₀.parameterFunctor (c v) hP₀).obj Z₀).coaction
        ∃ j : Hom ℂ C₀ ((N₀.parameterFunctor (c 0) hP₀).obj Z₀).V
            ((N₀.parameterFunctor (c v) hP₀).obj Z₀).V,
          Function.Bijective j ∧ ∀ u,
            N₀.parameterEvaluation hP₀ (c v) Z₀ (j u) =
              N₀.parameterEvaluation hP₀ (c 0) Z₀ u) :
    ∃ E : ∀ v : ℝ, (((N₀.parameterFunctor (c 0) hP₀).obj Z₀)).V ≃ₗ[ℂ] (((N₀.parameterFunctor (c v) hP₀).obj Z₀)).V,
      (∀ v, (E v).toLinearMap.rTensor C₀ ∘ₗ (((N₀.parameterFunctor (c 0) hP₀).obj Z₀)).coact =
        (((N₀.parameterFunctor (c v) hP₀).obj Z₀)).coact ∘ₗ (E v).toLinearMap) ∧
      (∀ v u, N₀.parameterEvaluation hP₀
          (c v) Z₀ (E v u) =
        N₀.parameterEvaluation hP₀
          (c 0) Z₀ u) ∧
      ∃ π : ℝ → 𝔥 →ₗ⁅ℂ⁆ Module.End ℂ (((N₀.parameterFunctor (c 0) hP₀).obj Z₀)).V,
        (∀ v X u, E v (π v X u) = (((N₀.parameterFunctor (c v) hP₀).obj Z₀)).action X (E v u)) ∧
        (∀ v X u, π v X u = π 0 X u + (v : ℂ) • (π 1 X u - π 0 X u)) ∧
        ∀ v X u, N₀.parameterEvaluation hP₀
            (c 0) Z₀ (π v X u - π 0 X u) =
          ((v : ℂ) * z X) •
            N₀.parameterEvaluation hP₀
              (c 0) Z₀ u := by
    let I₀ (v : ℝ) : GKModule.{0} P₀ :=
      (N₀.parameterFunctor (c v) hP₀).obj Z₀
    let : TauCeti.Comodule ℂ C₀ (I₀ 0).V := (I₀ 0).coaction
    have hex (v : ℝ) :
        let := (I₀ v).coaction;
        ∃ j : Hom ℂ C₀ (I₀ 0).V (I₀ v).V,
          Function.Bijective j ∧ ∀ u,
            N₀.parameterEvaluation hP₀ (c v) Z₀ (j u) =
              N₀.parameterEvaluation hP₀ (c 0) Z₀ u := hce v
    let j (v : ℝ) : let := (I₀ v).coaction;
        Hom ℂ C₀ (I₀ 0).V (I₀ v).V := Classical.choose (hex v)
    have hj (v : ℝ) : Function.Bijective (j v) := (Classical.choose_spec (hex v)).1
    have hje (v : ℝ) (u : (I₀ 0).V) :
        N₀.parameterEvaluation hP₀ (c v) Z₀ (j v u) =
          N₀.parameterEvaluation hP₀ (c 0) Z₀ u :=
      (Classical.choose_spec (hex v)).2 u
    let E (v : ℝ) : (I₀ 0).V ≃ₗ[ℂ] (I₀ v).V := by
      let : TauCeti.Comodule ℂ C₀ (I₀ v).V := (I₀ v).coaction
      exact LinearEquiv.ofBijective (j v).toLinearMap (hj v)
    have hE (v : ℝ) : (E v).toLinearMap.rTensor C₀ ∘ₗ (I₀ 0).coact =
        (I₀ v).coact ∘ₗ (E v).toLinearMap := by
      let : TauCeti.Comodule ℂ C₀ (I₀ v).V := (I₀ v).coaction
      exact (j v).map_coact
    have he (v : ℝ) (u : (I₀ 0).V) :
        N₀.parameterEvaluation hP₀ (c v) Z₀ (E v u) =
          N₀.parameterEvaluation hP₀ (c 0) Z₀ u := by
      let : TauCeti.Comodule ℂ C₀ (I₀ v).V := (I₀ v).coaction
      change N₀.parameterEvaluation hP₀ (c v) Z₀ (j v u) =
        N₀.parameterEvaluation hP₀ (c 0) Z₀ u
      exact hje v u
    let π : ℝ → 𝔥 →ₗ⁅ℂ⁆ Module.End ℂ (I₀ 0).V := fun v ↦
      ((E v).symm.conjAlgEquiv ℂ).toLieEquiv.toLieHom.comp (I₀ v).action
    let ev : (I₀ 0).V →ₗ[ℂ] Z₀.V := N₀.parameterEvaluation hP₀ (c 0) Z₀
    let ζ : Module.Dual ℂ 𝔥 := z
    have hspan : N₀.parabolicData.parabolic.toSubmodule ⊔
        P₀.inclusion.range.toSubmodule = ⊤ := hsp
    let j₀ : Hom ℂ C₀ (I₀ 0).V (I₀ 0).V :=
      Hom.id ℂ C₀ (I₀ 0).V
    let jEzero : Hom ℂ C₀ (I₀ 0).V (I₀ 0).V :=
      ⟨(E 0).toLinearMap, hE 0⟩
    let jdiff : Hom ℂ C₀ (I₀ 0).V (I₀ 0).V :=
      ⟨jEzero.toLinearMap - j₀.toLinearMap, by
        change (jEzero.toLinearMap - j₀.toLinearMap).rTensor C₀ ∘ₗ _ = _
        rw [LinearMap.rTensor_sub, LinearMap.sub_comp, LinearMap.comp_sub]
        simpa only [LinearMap.rTensor_def] using congrArg₂ (· - ·) jEzero.map_coact j₀.map_coact⟩
    have hzMap := N₀.parameterEvaluation_compactMap_eq_zero hP₀
      (c 0) Z₀ hspan jdiff (fun u ↦ by
        change ev (E 0 u - u) = 0
        rw [map_sub, he 0, sub_self])
    have hEzero (u : (I₀ 0).V) : E 0 u = u := by
      have hu := LinearMap.congr_fun hzMap u
      change E 0 u - u = 0 at hu
      exact sub_eq_zero.mp hu
    have hζ (T : AlgebraicGroupLieAlgebra ℂ C₀) : ζ (P₀.inclusion T) = 0 :=
      hz T
    have hd (v : ℝ) (Y : N₀.parabolicData.parabolic) :
        (c v).differential Y - (c 0).differential Y = (v : ℂ) * ζ Y.val := hc v Y
    have hEval (v : ℝ) (X : 𝔥) (u : (I₀ 0).V) :
        ev (π v X u - π 0 X u) = ((v : ℂ) * ζ X) • ev u := by
      let := (I₀ v).coaction
      let jv : Hom ℂ C₀ (I₀ 0).V (I₀ v).V :=
        ⟨(E v).toLinearMap, hE v⟩
      have h := N₀.parameterEvaluation_action_sub_of_matched_compact_maps
        hP₀ Z₀ (χ₁ := c 0) (χ₂ := c v) j₀ jv
        (fun x ↦ (he v x).symm) ((v : ℂ) • ζ) (hd v)
        (fun T ↦ by simp only [LinearMap.smul_apply, hζ T, smul_zero]) hspan X u
      have hi (y : (I₀ v).V) :
          ev ((E v).symm y) =
            N₀.parameterEvaluation hP₀ (c v) Z₀ y := by
        rw [← he v ((E v).symm y), LinearEquiv.apply_symm_apply]
      have hz (y : (I₀ 0).V) : (E 0).symm y = y :=
        (E 0).injective (by rw [LinearEquiv.apply_symm_apply, hEzero])
      rw [map_sub]
      change ev ((E v).symm ((I₀ v).action X (E v u))) -
        ev ((E 0).symm ((I₀ 0).action X (E 0 u))) = _
      rw [hi, hz, hEzero]
      exact h
    let κ : WithConv (C₀ →ₐ[ℂ] ℂ) →* WithConv (C₀ →ₐ[ℂ] ℂ) := MonoidHom.id _
    have hκ : SeparatingPointFamily (fun k ↦ (κ k).ofConv) := by
      intro a b hab
      apply hA a b
      intro p
      exact hab (toConv p)
    let ρ : Representation ℂ (WithConv (C₀ →ₐ[ℂ] ℂ)) (I₀ 0).V :=
      (pointRepresentation (I₀ 0).coaction).comp κ
    have hcov (v : ℝ) (k : WithConv (C₀ →ₐ[ℂ] ℂ)) (X : 𝔥) (u : (I₀ 0).V) :
        ρ k (π v X u) = π v (atPoint (κ k).ofConv P₀.adjoint X) (ρ k u) := by
      let ρv := (pointRepresentation (I₀ v).coaction).comp κ
      have hn (w : (I₀ 0).V) : ρv k (E v w) = E v (ρ k w) :=
        atPoint_natural (κ k).ofConv («c» := (I₀ 0).coaction) («d» := (I₀ v).coaction)
          (E v).toLinearMap (hE v) w
      have hp (Y : 𝔥) (w : (I₀ 0).V) :
          E v (π v Y w) = (I₀ v).action Y (E v w) :=
        (E v).apply_symm_apply _
      apply (E v).injective
      calc
        E v (ρ k (π v X u)) = ρv k (E v (π v X u)) := (hn _).symm
        _ = ρv k ((I₀ v).action X (E v u)) := congrArg (ρv k) (hp X u)
        _ = (I₀ v).action (atPoint (κ k).ofConv P₀.adjoint X) (ρv k (E v u)) :=
          (I₀ v).atPoint_action (κ k).ofConv X (E v u)
        _ = E v (π v (atPoint (κ k).ofConv P₀.adjoint X) (ρ k u)) :=
          (congrArg ((I₀ v).action (atPoint (κ k).ofConv P₀.adjoint X)) (hn u)).trans
            (hp _ _).symm
    refine Exists.intro E ?_
    constructor
    · exact hE
    constructor
    · exact he
    refine Exists.intro π ?_
    constructor
    · intro v X u
      change E v ((E v).symm ((I₀ v).action X (E v u))) = _
      exact (E v).apply_symm_apply _
    constructor
    · intro v X u
      apply sub_eq_zero.mp
      apply N₀.parameterEvaluation_separating_compact_translates
        hP₀ Z₀ hspan κ hκ (c 0)
      intro k
      let Y := atPoint (κ k).ofConv P₀.adjoint X
      let f := ρ k u
      change ev (ρ k (π v X u - (π 0 X u + (v : ℂ) • (π 1 X u - π 0 X u)))) = 0
      simp only [map_sub, map_add, map_smul, hcov]
      have ht := hEval v Y f
      have h1 := hEval 1 Y f
      rw [map_sub] at ht h1
      simp only [Complex.ofReal_one, one_mul] at h1
      change ev (π v Y f) - (ev (π 0 Y f) + (v : ℂ) • (ev (π 1 Y f) - ev (π 0 Y f))) = 0
      rw [h1, smul_smul, ← ht]
      abel
    · change ∀ v X u, ev (π v X u - π 0 X u) = ((v : ℂ) * ζ X) • ev u
      exact hEval

  have hzero : D.exponentsAt 0 = D.exponents := by
    ext i
    simp [exponentsAt]
  have hspan : (N).parabolicData.parabolic.toSubmodule ⊔
      (P).pairCoordinates.inclusion.range.toSubmodule = ⊤ := by
    exact (congrArg (fun Q : LieSubalgebra ℂ g ↦
      (N).parabolicData.parabolic.toSubmodule ⊔ Q.toSubmodule = ⊤)
      (P).range_eq_fixed).mpr
        (quaternionicNormalizedParabolic_compact_sum (s := s) m)
  have hz (T : AlgebraicGroupLieAlgebra ℂ A) :
      quaternionicMovingBlockTrace m D.moving ((P).inclusion T) = 0 :=
    quaternionicMovingBlockTrace_compact_zero m D.moving T
  have hc (v : ℝ) (Y : (N).parabolicData.parabolic) :
      (χ (D.exponentsAt v)).differential Y - (χ (D.exponentsAt 0)).differential Y =
        (v : ℂ) * quaternionicMovingBlockTrace m D.moving Y.val := by
    simpa only [hzero] using D.normalizedStandardParametersAt_differential v Y
  exact hgeneral (N) (P).preservesBracket (Z lam) (fun v ↦ χ (D.exponentsAt v))
    (quaternionicMovingBlockTrace m D.moving) hspan hz hc
    (quaternionicCompactProductAlgebraicPointsSeparate (s + m) s)
    (fun v ↦ quaternionicResidualOrdinaryStandardModule_exists_compactEquiv
      s m lam (D.exponentsAt 0) (D.exponentsAt v))

end QuaternionicDeformationParameters
end ClassicalFPP.SectionFive
