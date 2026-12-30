import ClassicalFPP.SectionEightUnitaryUpper
import ClassicalFPP.SectionEightComponentDual
import AlgebraicFPP.ExteriorCartan
import AlgebraicFPP.UnitaryCompactDifferential

/-! The compact differential gives every required highest weight on the covering product. -/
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

theorem component_highest (L : 𝔨 →ₗ⁅ℂ⁆ 𝔨₀)
    (X : 𝔨₁ →ₗ⁅ℂ⁆ (L₀)) (Y : 𝔨₂ →ₗ⁅ℂ⁆ (L₂))
    (hd : ∀ Z, (X (pr₁ (L Z))).val + (Y (pr₂ (L Z))).val = Q.ambientPair.inclusion Z)
    {φ : F →ₐc[ℂ] (Bprod)} {τ₂ : CompactType A₂} {ζ : Module.Dual ℂ D.h}
    (E : ExteriorCartan V φ τ₂ ζ) (hL : ∀ D, E.lift D = L D)
    (u : ℝ) (τ : CompactType A₁) (w : UnitaryWeight p₀ q₀)
    (hw : UnitaryCompactHighest (p := p₀) (q := q₀)
      (fun D ↦ C.unitaryLie V S hg a ha (X D)) u τ w) :
    E.FirstHighest τ (C.componentDual S a w + C.componentTwist S a u) := by
  obtain ⟨v,hv,hdiag,hupper⟩ := hw
  refine ⟨v,hv,?_,?_⟩
  · intro H
    rw [hL,C.untwisted_dual]
    let x := X (pr₁ (L (V.tangent H)))
    let y := Y (pr₂ (L (V.tangent H)))
    have h : x.val + y.val = H.val.val := (hd _).trans
      ((show (Q.leviPair.inclusion (V.tangent H)).val = Q.ambientPair.inclusion (V.tangent H)
         from DFunLike.congr_fun Q.levi_inclusion _).symm.trans (V.tangent_eq H))
    have h₀ (i j : Fin m₁) (hij : i ≠ j) :
        C.unitaryLie V S hg a ha x i j = 0 := by
      rw [C.unitary_restrict_diagonal V S hg a ha x y H h,diagonal_apply_ne _ hij]
    have hv' := hdiag (pr₁ (L (V.tangent H)))
      (fun i j hij ↦ h₀ _ _ (fun hh ↦ hij (Sum.inl.inj (finSumFinEquiv.injective hh))))
      (fun i j hij ↦ h₀ _ _ (fun hh ↦ hij (Sum.inr.inj (finSumFinEquiv.injective hh))))
    simp only [← C.unitary_restrict_top V S hg a ha x y H h,
      ← C.unitary_restrict_bottom V S hg a ha x y H h]
    exact hv'
  intro Z hZ
  rw [hL]
  obtain ⟨U,hU,h⟩ := hZ
  have he := (hd Z).trans (show U.val = Q.ambientPair.inclusion Z from h).symm
  obtain ⟨h₁,h₂⟩ := C.unitary_upper V S hg a ha _ _ U he hU
  exact hupper _ h₁ h₂

end StarCoordinates

end ClassicalFPP.SectionEight
