import ClassicalFPP.SectionEightExchangeExponent
import ClassicalFPP.SectionEightExchangeOrbit
import AlgebraicFPP.SphericalParabolicCorrection

/-! Parabolic correction for two adjacent planes, with no condition
on the order of the spectator exponents. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
open RationalComodule
open SectionSix Active
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "G" => Matrix J J ℂ
local notation "θ" => complexificationLieEquiv P.theta
open SphericalMoments
variable (i : Fin r)
local notation "a₁" => i.castSucc
local notation "a₂" => i.succ
local notation "h₁₂" => (Fin.castSucc_lt_succ.ne : i.castSucc ≠ i.succ)
local notation "F₀" => pairFrame hd a₁ a₂ h₁₂
local notation "W" => C.project (F₀)
local notation "H" => C.splitAxis hd a₁ - C.splitAxis hd a₂
local notation "S" => C.splitAxis hd a₁ + C.splitAxis hd a₂
local notation "T₀" => ((C.splitCoroot hd a₁ : P.k) : 𝔤) + ((C.splitCoroot hd a₂ : P.k) : 𝔤)
local notation "Y₀" => C.blockElement hd (exchangeHeight i)
local notation "q" => C.splitParabolic hd
local notation "q₀" => C.exchangeParabolic hd i

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
open Langlands.HarishChandra ABPTV CategoryTheory SectionNine SectionNine.CompactInduction
open WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups

variable {R : P.pairCoordinates.Presentation}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (hB : AlgebraicPointsSeparate B) (u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)
  (κ : (B →ₐ[ℂ] ℂ) → R.K) (hκ : ∀ (p : B →ₐ[ℂ] ℂ) f, p (u f) = R.point (κ p) f)
  (hfix : ∀ p, R.pair.adjoint (κ p) (C.blockElement hd (exchangeHeight i)) =
    C.blockElement hd (exchangeHeight i))
  (d : Fin 4 → AlgebraicGroupLieAlgebra ℂ B)
  (hrot : ∀ j, P.pairCoordinates.inclusion (coordinateTangentMap u (d j)) =
    (C.rotation (pairFrame hd i.castSucc i.succ Fin.castSucc_lt_succ.ne) j).val)

local notation "I" => Fin (r+1)
local notation "X₀" p:arg => W (R.pair.adjoint (κ p) (H))
local notation "E" => quaternionUnit
local notation "E'" => (fun j ↦ Matrix.adjugate (quaternionUnit j))
local notation "Z₀" => polarFunction u P.pairCoordinates (W) (H)

include hfix in
theorem exchange_fixed_at (p : B →ₐ[ℂ] ℂ) :
    atPoint (R.point (κ p)) P.adjoint (Y₀) = Y₀ := by
  rw [show atPoint (R.point (κ p)) P.adjoint = R.pair.adjoint (κ p) from R.adjoint _,hfix]

include hrot in
theorem exchange_derivative (j : Fin 4) (Y : 𝔤) :
    W ⁅P.pairCoordinates.inclusion (coordinateTangentMap u (d j)),Y⁆ =
      generator (E j) (E' j) * W Y - W Y * generator (E j) (E' j) := by
  rw [hrot]
  exact C.project_rotation_lie (F₀) j Y

include hA hK hfix in
theorem exchange_traceless_at (p : B →ₐ[ℂ] ℂ) : X₀ p ∈ traceless := by
  have he : atPoint (R.point (κ p)) P.adjoint = R.pair.adjoint (κ p) := R.adjoint _
  rw [← he]
  exact C.exchange_traceless hd i hA hK _ (C.exchange_fixed_at hd i κ hfix p)

include hA hK hfix in
theorem exchange_square_at (p : B →ₐ[ℂ] ℂ) : X₀ p * X₀ p = 1 := by
  have he : atPoint (R.point (κ p)) P.adjoint = R.pair.adjoint (κ p) := R.adjoint _
  rw [← he]
  exact C.exchange_square_identity hd i hA hK _ (C.exchange_fixed_at hd i κ hfix p)

include hA hK hfix hrot hκ hB in
theorem exchange_correction (x : I → ℝ)
    (hD : ∀ j, compactLeftDifferential (d j) (Z₀) =
      -transverseFunction u P.pairCoordinates (W) (H) (E j))
    (Z : q) :
    ∃ β : Fin 4 → B, ∃ t : B,
      (∑ j, β j * compactLeftDifferential (d j) (Z₀) = (Z₀) * t) ∧
      ∀ p : B →ₐ[ℂ] ℂ, ∃ U : q, R.pair.adjoint (κ p) Z.val =
        U.val + ∑ j, p (β j) • P.pairCoordinates.inclusion (coordinateTangentMap u (d j)) ∧
        splitExponent δ x (C.axial hd U.val) =
          p (splitExponent δ (x ∘ adjacent i) (C.axial hd Z.val) • (1 : B) +
            (∑ j, compactLeftDifferential (d j) (β j)) +
            (polarExponent (Fintype.card (Fin 4)) (exchangeParameter δ x)
              (adjacent i) i : ℂ) • t) := by
  have he (p) : atPoint (R.point (κ p)) P.adjoint = R.pair.adjoint (κ p) := R.adjoint _
  have hX := C.exchange_traceless_at hd i hA hK κ hfix
  have hfix' := C.exchange_fixed_at hd i κ hfix
  have hw (j : Fin 4) :
      W (P.pairCoordinates.inclusion (coordinateTangentMap u (d j))) = generator (E j) (E' j) := by
    rw [hrot]
    exact C.project_rotation (F₀) j
  have hr (j : Fin 4) : P.pairCoordinates.inclusion (coordinateTangentMap u (d j)) ∈ q₀ := by
    rw [hrot]
    exact C.exchange_rotation_mem hd i j
  have ha (j : Fin 4) :
      C.axial hd (P.pairCoordinates.inclusion (coordinateTangentMap u (d j))) = 0 := by
    rw [hrot,C.axial_compact]
  have hs (V : q) (p) (j : I) (hj : j ≠ a₁) (hk : j ≠ a₂) :
      C.axial hd (R.pair.adjoint (κ p) V.val) j = C.axial hd V.val j := by
    rw [← he]
    exact C.exchange_spectator hd i hA hK _ (hfix' p) V.val j hj hk
  have ht (V : q) (p) :
      C.axial hd (R.pair.adjoint (κ p) V.val) a₁ + C.axial hd (R.pair.adjoint (κ p) V.val) a₂ =
      C.axial hd V.val a₁ + C.axial hd V.val a₂ := by
    rw [← he]
    exact C.exchange_sum hd i hA hK _ (hfix' p) V.val
  have hsub (V : q) (p) : R.pair.adjoint (κ p) V.val ∈ q₀ := by
    rw [← he]
    exact C.exchange_translated hd i _ (hfix' p) V.property
  have hy (V : q) (p) :
      let Y := W (R.pair.adjoint (κ p) V.val)
      X₀ p * (X₀ p * Y - Y * X₀ p) - (X₀ p * Y - Y * X₀ p) * X₀ p =
        (X₀ p * Y - Y * X₀ p) + (X₀ p * Y - Y * X₀ p) := by
    rw [← he]
    exact C.exchange_quadratic hd i hA hK _ (hfix' p) V.val V.property
  have hp (V : q) (p) :
      let Y := W (R.pair.adjoint (κ p) V.val)
      (Y * X₀ p).trace + Y.trace = 2 * (Fintype.card (Fin 2) : ℂ) * C.axial hd V.val a₁ := by
    rw [← he]
    exact C.exchange_trace hd i hA hK _ (hfix' p) V.val
  have h := parabolic_correction hB u κ hκ (W) (H) E E' d (C.exchange_derivative hd i u d hrot)
    quaternionUnit_right quaternionUnit_left quaternionUnit_lower hw (q) (q₀)
    (C.exchange_lower hd i) hr (C.axial hd) ha (exchangeParameter δ x) (adjacent i) i hs ht
    (fun Y _ ↦ C.first_trace hd a₁ a₂ h₁₂ hA hK Y)
    (fun Y _ ↦ C.second_trace hd a₁ a₂ h₁₂ hA hK Y) hsub
    (fun p ↦ transverse_expansion (hX p))
    (fun p ↦ (congrArg Matrix.toBlocks₁₁ (coordinates_of_mem (hX p))).symm)
    (fun p ↦ (congrArg Matrix.toBlocks₂₂ (coordinates_of_mem (hX p))).symm)
    (C.exchange_square_at hd i hA hK κ hfix) hy hp hD Z
  simp only [source_normalization] at h
  simp only [exchange_normalization] at h
  exact h

end ClassicalFPP.SectionEight.StarCoordinates
