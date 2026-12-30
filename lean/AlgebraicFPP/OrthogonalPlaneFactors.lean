import AlgebraicFPP.OrthogonalPlaneSelection
import AlgebraicFPP.LiePlaneFactors

/-! Compact coordinate axes of the two summands on the original
orthogonal Levi. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "basis₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
  P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)

variable (s : PlaneSigns a b ε δ)
local notation "e₀" => s.basis (basis₀)

local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "d₀" => (dC) (fun i ↦ (basis₀) i C.compactGrading)
local notation "X₀" => Q.grading.val

local notation "S₁" => intervalSupport (d₀)
local notation "L₁" => block (φ) (S₁) (X₀)
local notation "L₂" => block (φ) (S₁)ᶜ (X₀)
local notation "ho" => orthogonalCompactOpposite_involutive (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q}
local notation "F₁" => PairedLevel (opp) (S₁) (d₀) (1 : ℂ) (s.unitaryAxis R)
local notation "hdiag" => signature_paired_grading P hθ D Q C hD

theorem signature_plane_factors
    (E : F₁)
    (L : ((L₁) × (L₂)) ≃ₗ⁅ℂ⁆ Q.l)
    (hL : ∀ (x : L₁) (y : L₂), (L (x,y)).val = x.val + y.val) :
    LiePlaneFactors C L (e₀) R.top R.bottom := by
  let a₀ := planeAxes (e₀)
  let axis (i : Ix) := LieSubalgebra.inclusion Q.cartan_le_levi (C.includeCompact (a₀ i))
  have he (i : Ix) : ((φ) (axis i).val).val =
      Matrix.diagonal ((dC) (fun k ↦ (basis₀) k (a₀ i))) := by
    change ((φ) (C.includeCompact (a₀ i)).val).val = _
    rw [C.include_eq]
    exact signature_compact_diagonal P hθ D hD (a₀ i)
  have h₁ (i : Ix) (hi : i ∉ Set.range R.inclusion) : (L.symm (axis i)).1 = 0 := by
    have hf := E.first_diagonal (φ) (X₀) (hdiag) L hL (axis i) _ (he i)
    have hg := congrArg Matrix.diagonal (s.unitaryAxis_outside R (basis₀) i hi)
    exact (E.equiv (φ) (X₀) (hdiag)).injective
      (hf.trans (hg.trans ((show Matrix.diagonal (0 : Fin (p+q) → ℂ) = 0 by simp).trans
        (map_zero (E.equiv (φ) (X₀) (hdiag))).symm)))
  have h₂ (i : Ix) (hi : i ∈ Set.range R.inclusion) : (L.symm (axis i)).2 = 0 := by
    apply PairedLevel.second_zero (φ) (X₀) L hL
    rw [he]
    exact s.axis_supported R (basis₀) C.compactGrading E i hi
  refine ⟨fun i hi ↦ h₁ (.inl i) ?_,fun j hj ↦ h₁ (.inr j) ?_,
    fun i ↦ h₂ (.inl (R.top i)) ⟨.inl i,rfl⟩,
    fun j ↦ h₂ (.inr (R.bottom j)) ⟨.inr j,rfl⟩⟩
  · exact fun hx ↦ hi ((R.top_range i).mpr ((R.range_iff _).mp hx))
  exact fun hx ↦ hj ((R.bottom_range j).mpr ((R.range_iff _).mp hx))

end ClassicalFPP.SectionSix
