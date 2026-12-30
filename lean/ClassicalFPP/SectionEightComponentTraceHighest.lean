import ClassicalFPP.SectionEightComponentHighest
import AlgebraicFPP.CompactTranslation
import AlgebraicFPP.TangentHighestEquiv
import AlgebraicFPP.CoveringCompactHighest

/-! Highest weight of the first differential before integration of the trace character. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open CompactFactor SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (hD : D.HasKillingNorm)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice
open SectionFour
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.unitaryGrade)
  (a : ℝ) (ha : 0 < a)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "t₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "b₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a
local notation "z₁" => (fun i ↦ (Sites.unitaryGrade S i : ℂ))
local notation "m₁" => (p₀ + q₀)
local notation "Π₁" => Sites.componentSupport S a
local notation "D₀" => diagonalEntries (z₁)
local notation "L₀" => CompactFactor.block (StarCoordinates.phi C) (Π₁) ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "j₀" => Sites.componentAxis S a
local notation "L₂" => CompactFactor.block (StarCoordinates.phi C) (Π₁)ᶜ ((ProperThetaStableParabolic.grading Q) : 𝔤)
local notation "inc" => Q.leviPair.inclusion

namespace StarCoordinates
open RationalComodule
variable {A₁ A₂ : Type} [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ F
local notation "𝔨₀" => AlgebraicGroupLieAlgebra ℂ (Bprod)
local notation "𝔨₁" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁)
local notation "𝔨₂" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₂)
local notation "pr₁" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₁)
  (B := Bprod) (productCoordinateInl A₁ A₂)
local notation "pr₂" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₂)
  (B := Bprod) (productCoordinateInr A₁ A₂)

theorem component_translated_highest (L : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀)
    (X : 𝔨₁ →ₗ⁅ℂ⁆ (L₀)) (Y : 𝔨₂ →ₗ⁅ℂ⁆ (L₂))
    (hd : ∀ Z, (X (pr₁ (L Z))).val + (Y (pr₂ (L Z))).val = Q.ambientPair.inclusion Z)
    {φ : F →ₐc[ℂ] (Bprod)} {τ₂ : CompactType A₂} {ζ : Module.Dual ℂ D.h}
    (E : ExteriorCartan V φ τ₂ ζ) (hL : ∀ D, E.lift D = L D)
    (u : ℝ) (τ : CompactType A₁) (w : UnitaryWeight p₀ q₀)
    (hw : UnitaryCompactHighest (p := p₀) (q := q₀)
      (fun D ↦ C.unitaryLie V S hg a ha (X D)) 0 τ w)
    (ℓ : 𝔨₁ →ₗ⁅ℂ⁆ ℂ)
    (hℓ : ∀ Z, ℓ Z = -(u : ℂ) * (C.unitaryLie V S hg a ha (X Z)).trace) :
    V.TangentHighest ((shiftedAction (compactAction τ) ℓ).comp ((pr₁).comp L))
      (C.componentDual S a w + C.componentTwist S a u) := by
  letI := τ.action
  have hh := C.component_highest V S hg a ha L X Y hd E hL 0 τ w hw
  have hz : C.componentTwist S a 0 = 0 := by
    simp [componentTwist,componentDual]
  rw [hz,add_zero] at hh
  obtain ⟨v,hv,hdiag,hupper⟩ := hh
  refine ⟨v,hv,?_,?_⟩
  · intro H
    let x := X (pr₁ (L (V.tangent H)))
    let y := Y (pr₂ (L (V.tangent H)))
    have h : x.val + y.val = H.val.val := (hd _).trans
      ((show (Q.leviPair.inclusion (V.tangent H)).val = Q.ambientPair.inclusion (V.tangent H)
         from DFunLike.congr_fun Q.levi_inclusion _).symm.trans (V.tangent_eq H))
    have ht : ℓ (pr₁ (L (V.tangent H))) = C.componentTwist S a u H := by
      rw [hℓ]
      change -(u : ℂ) * (C.unitaryLie V S hg a ha x).trace = _
      rw [SectionSeven.PairCover.row_trace]
      simp only [C.unitary_restrict_top V S hg a ha x y H h,
        C.unitary_restrict_bottom V S hg a ha x y H h,componentTwist,componentDual,
        LinearMap.neg_apply,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,
        smul_eq_mul,← Finset.mul_sum,Finset.sum_neg_distrib]
      ring
    change compactAction τ (pr₁ (L (V.tangent H))) v + ℓ (pr₁ (L (V.tangent H))) • v = _
    rw [ht,LinearMap.add_apply,add_smul]
    have he := hdiag H
    rw [hL] at he
    exact congrArg (fun z ↦ z + C.componentTwist S a u H • v) he
  intro Z hZ
  have hv' := hupper Z hZ
  rw [hL] at hv'
  obtain ⟨U,hU,h⟩ := hZ
  have he := (hd Z).trans (show U.val = Q.ambientPair.inclusion Z from h).symm
  obtain ⟨h₁,h₂⟩ := C.unitary_upper V S hg a ha _ _ U he hU
  have ht : ℓ (pr₁ (L Z)) = 0 := by
    rw [hℓ,SectionSeven.PairCover.row_trace]
    simp only [show ∀ i : Fin p₀, C.unitaryLie V S hg a ha (X (pr₁ (L Z)))
        (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl i)) = 0 from
          fun i ↦ h₁ i i (lt_irrefl _),
      show ∀ j : Fin q₀, C.unitaryLie V S hg a ha (X (pr₁ (L Z)))
        (finSumFinEquiv (.inr j)) (finSumFinEquiv (.inr j)) = 0 from
          fun j ↦ h₂ j j (lt_irrefl _),Finset.sum_const_zero,add_zero,mul_zero]
  change compactAction τ (pr₁ (L Z)) v + ℓ (pr₁ (L Z)) • v = 0
  rw [ht,zero_smul,add_zero]
  exact hv'

end StarCoordinates

end ClassicalFPP.SectionEight
