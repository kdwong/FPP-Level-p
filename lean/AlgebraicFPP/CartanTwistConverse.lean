import AlgebraicFPP.CartanTwistCriterion
import AlgebraicFPP.CartanTwistInner
import AlgebraicFPP.HCInvariant

/-! The converse pairing construction for the Cartan twist. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]
  (X : HC.{u} R.pair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "V" => inCoordinates (P := P.pairCoordinates) R X

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
/-- A Hermitian form together with a Cartan intertwiner determines a
nonzero pairing invariant for the compact real form. -/
theorem compactRealFormPairing_of_hermitian_twist (hs : Simple X)
    (hh : IsHermitian (P := P) R X) (ht : IsIsomorphicToCartanTwist (P := P) R X) :
    HasCompactRealFormPairing (P := P) X := by
  obtain ⟨H, hH⟩ := hh
  obtain ⟨T, hK, hL⟩ := ht
  let b := H.toForm.compl₂ T.toLinearMap
  refine ⟨b, ?_, ?_, ?_⟩
  · intro hz
    let : Nontrivial X.obj.V := ((inCoordinates_simple (P := P.pairCoordinates) R X).mp hs).1
    obtain ⟨v, hv⟩ := exists_ne (0 : X.obj.V)
    apply hv
    apply hH.1
    intro w
    obtain ⟨z, rfl⟩ := T.surjective w
    change b v z = 0
    rw [hz]
    rfl
  · intro k v w
    have hk := (Representations.colinear_iff (V) (V) T.toLinearMap).mp hK.symm
    have he (u : X.obj.V) : actAtRealPoint R X k u =
        X.obj.compactAction (realInclusion (P := P) R (toConv k)) u :=
      actAtRealPoint_eq R X (toConv k) u
    have hc : T (actAtRealPoint R X k w) = actAtRealPoint R X k (T w) := by
      rw [he, he]
      exact hk _ _
    change H.toForm (actAtRealPoint R X k v) (T (actAtRealPoint R X k w)) = H.toForm v (T w)
    rw [hc]
    exact H.property.2.1 k v (T w)
  · intro x v w
    change H.toForm (X.obj.lieAction (1 ⊗ₜ[ℝ] x) v) (T w) +
      H.toForm v (T (X.obj.lieAction (1 ⊗ₜ[ℝ] P.theta x) w)) = 0
    rw [hL, P.isCartan.1 x]
    exact H.property.2.2 x v (T w)

variable (hr : P.AdjointDefinedOverReal)
  (hd : SeparatingPointFamily (fun k : A₀ →ₐ[ℝ] ℝ ↦ complexPoint A₀ k))

local notation "γ" => P.pairCoordinatesConjugation hr
local notation "D" => restrictedHermitianDual (V) (γ) R.separates P.preservesBracket
local notation "ev" => restrictedHermitianEvaluation (V) (γ) R.separates P.preservesBracket

include hr hd in
/-- For a simple module fixed by the Cartan twist, Hermiticity is
equivalent to the existence of the compact real form pairing. -/
theorem compactRealFormPairing_iff_hermitian_of_twist (hs : Simple X)
    (ht : IsIsomorphicToCartanTwist (P := P) R X) :
    HasCompactRealFormPairing (P := P) X ↔ IsHermitian (P := P) R X :=
  ⟨fun hc ↦ (cartanTwist_iff_hermitian_of_pairing X hr hd hs hc).mp ht,
    fun hh ↦ compactRealFormPairing_of_hermitian_twist X hs hh ht⟩

include hr hd in
/-- For a simple Hermitian module, the compact real form pairing exists
precisely when the Cartan twist fixes the isomorphism class. -/
theorem compactRealFormPairing_iff_twist_of_hermitian (hs : Simple X)
    (hh : IsHermitian (P := P) R X) :
    HasCompactRealFormPairing (P := P) X ↔ IsIsomorphicToCartanTwist (P := P) R X :=
  ⟨fun hc ↦ (cartanTwist_iff_hermitian_of_pairing X hr hd hs hc).mpr hh,
    compactRealFormPairing_of_hermitian_twist X hs hh⟩

include hr hd in
/-- When the Cartan involution is inner and the compact group is connected,
the equivalence of the two form conditions holds for arbitrary infinitesimal
character. -/
theorem compactRealFormPairing_iff_hermitian_of_inner (hs : Simple X)
    (k : R.K) (hk : ∀ z, R.pair.adjoint k z = complexificationLieEquiv P.theta z)
    (hc : ∀ a : A, a * a = a → a = 0 ∨ a = 1) :
    HasCompactRealFormPairing (P := P) X ↔ IsHermitian (P := P) R X :=
  compactRealFormPairing_iff_hermitian_of_twist X hr hd hs
    (cartanTwist_of_inner_connected X k hk hc)

end ClassicalFPP.ABPTV
