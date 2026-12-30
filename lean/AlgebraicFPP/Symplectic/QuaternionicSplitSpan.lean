import AlgebraicFPP.Symplectic.QuaternionicCentralizer
import AlgebraicFPP.Symplectic.QuaternionicTraceCoordinates
import ClassicalFPP.SectionFiveQuaternionicOrdinaryArbitrarySplit
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactTangent

/-! The compact and split directions of the regular quaternionic Levi. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule TauCeti.Comodule WithConv
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1450000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
open CompactMultiplicity

private theorem add_sub_in_subspace {V : Type} [AddCommGroup V] [Module ℂ V]
    (U : Submodule ℂ V) (X Y : V) (hp : X + Y ∈ U) (hn : X - Y ∈ U) : X ∈ U := by
  have he : (X + Y) + (X - Y) = (2 : ℂ) • X := by rw [two_smul]; abel
  have ht := U.add_mem hp hn
  rw [he] at ht
  have ht' := U.smul_mem (2 : ℂ)⁻¹ ht
  rwa [inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at ht'

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ)
local notation "d" => quaternionicResidualRegularParameters s
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "S" => quaternionicResidualSplitElement s m d
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] S
local notation "q" => quaternionicResidualOrdinaryParabolic s m d
local notation "L" => quaternionicResidualOrdinaryLevi s m d
local notation "M" => quaternionicResidualOrdinaryLeviPair s m d
local notation "A₀" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "σ" => complexificationConjugation g₀
local notation "θ" => complexificationLieEquiv (P).theta
local notation "γ" => CoordinateConjugation.complexification A₀

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

local notation "Γ" => (P).pairCoordinatesConjugation
  (originalQuaternionicSymplecticCartanPair_real (s + m) s)


local notation "R" t:max => quaternionicResidualOrdinarySplitLeviElement s m t

/-- The noncompact summand of the centralizer is the complexification
of the split subspace, with the paired matrix coefficients as coordinates. -/
theorem noncompact_regular_levi_sum (X : L) (hx : θ X.val = -X.val) :
    X = ∑ i : Fin s, pairedSplitEntry s m i X.val • (R (Pi.single i 1)) := by
  let f (i : Fin s) := R (Pi.single i 1)
  let a (i : Fin s) := pairedSplitEntry s m i X.val
  let Y : L := ∑ i, a i • f i
  have e : Y.val = ∑ i, a i • (f i).val := by
    change (L).incl (∑ i, a i • f i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul (L).incl _ _
  have hθ (i : Fin s) : θ (f i).val = -(f i).val := by
    let t : Fin s → ℝ := Pi.single i 1
    change θ ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m t) =
      -((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m t)
    have ht : (P).theta (quaternionicResidualSplitElement s m t) =
        -quaternionicResidualSplitElement s m t := quaternionicResidualSplitElement_theta s m t
    rw [complexificationLieEquiv_tmul, ht, TensorProduct.tmul_neg]
  have hy : θ Y.val = -Y.val := by
    rw [e, map_sum]
    simp only [map_smul, hθ, smul_neg, Finset.sum_neg_distrib]
  change X = Y
  apply sub_eq_zero.mp
  apply Subtype.ext
  refine noncompact_centralizer_zero s m d
    (fun i ↦ (quaternionicResidualRegularParameters_positive s i).ne')
    (quaternionicResidualRegularParameters_square_injective s) (X - Y).val ?_ (X - Y).property ?_
  · change θ (X.val - Y.val) = -(X.val - Y.val)
    rw [map_sub, hx, hy, neg_sub_neg, neg_sub]
  · intro i
    change pairedSplitEntry s m i (X.val - Y.val) = 0
    have hf (j : Fin s) : pairedSplitEntry s m i (f j).val =
        (((Pi.single j 1 : Fin s → ℝ) i) : ℂ) :=
      pairedSplitEntry_split s m (Pi.single j 1) i
    rw [map_sub, e, map_sum]
    simp [map_smul, hf, Pi.single_apply, a, apply_ite Complex.ofReal, mul_ite]

/-- A complex subspace of the regular ordinary Levi containing its
compact tangent algebra and its real split directions is the full Levi. -/
theorem regular_levi_spanned (U : Submodule ℂ (L))
    (hk : ∀ D, (M).inclusion D ∈ U) (hs : ∀ t, (R t) ∈ U) (X : L) : X ∈ U := by
  let Y : L := ⟨θ X.val, ordinaryLevi_theta s m d _ X.property⟩
  have hθ : Function.Involutive θ := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul c T => simp only [complexificationLieEquiv_tmul, (P).isCartan.1 T]
  have hx : θ X.val = Y.val := rfl
  have hy : θ Y.val = X.val := hθ _
  have hp : X + Y ∈ U := by
    have hkp : (X + Y).val ∈ (P).inclusion.range := by
      rw [(P).range_eq_fixed, SectionFour.complexified_fixed_iff (P).theta (P).isCartan.1]
      change θ (X.val + Y.val) = X.val + Y.val
      rw [map_add, hx, hy]
      exact add_comm Y.val X.val
    have hq : (X + Y).val ∈ (quaternionicLieCentralizerAmbientPair (s + m) s H).inclusion.range := by
      rw [quaternionicResidualOrdinaryCompactTangent_range s m d]
      exact ⟨hkp, adjointCentralizer_le_nonnegative H (X + Y).property⟩
    obtain ⟨D, hD⟩ := hq
    have he : (M).inclusion D = X + Y := Subtype.ext hD
    exact (congrArg (fun z : L ↦ z ∈ U) he).mp (hk D)
  have hn : X - Y ∈ U := by
    have hm : θ (X - Y).val = -(X - Y).val := by
      change θ (X.val - Y.val) = -(X.val - Y.val)
      rw [map_sub, hx, hy, neg_sub]
    rw [noncompact_regular_levi_sum s m _ hm]
    exact Submodule.sum_mem U fun i _ ↦ U.smul_mem _ (hs _)
  exact add_sub_in_subspace U X Y hp hn

end ClassicalFPP.SectionFive
