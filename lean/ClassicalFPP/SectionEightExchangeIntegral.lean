import ClassicalFPP.SectionEightExchangeCorrection
import AlgebraicFPP.CharacterPolarIntegral
import AlgebraicFPP.SphericalPolarStabilizer

/-! The adjacent exchange on the ordinary induced module with a compact
character on the orthogonal group or its spin cover. -/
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

open CompactHecke

variable {X : HC.{0} R.pair} (F : CharacterCoefficient R X)

include hA hK hB hκ hfix hrot in
/-- The integral functional for a strict adjacent exchange. The
inducing exponent has the ordinary half-sum shift. The compact
character is retained, including its residual compact contribution. -/
theorem exchange_integral {M : Subgroup R.K}
    (hm : ∀ m ∈ M, ∀ v, F.value (X.obj.compactAction m v) = F.character m * F.value v)
    (hmH : ∀ m ∈ M, R.pair.adjoint m (H) = H)
    (hmκ : ∀ m ∈ M, ∃ t : WithConv (B →ₐ[ℂ] ℂ), κ t.ofConv = m)
    (Λ : Module.Dual ℂ B) (h1 : Λ 1 = 1) (hΛ : IsLeftIntegral (toConv Λ))
    (hR : ∀ t : WithConv (B →ₐ[ℂ] ℂ), ∀ b,
      Λ (atPoint t.ofConv (inferInstance : TauCeti.Comodule ℂ B B) b) = Λ b)
    (ψ : Module.Dual ℂ (𝔤))
    (hi : ∀ (p : B →ₐ[ℂ] ℂ) (Z : q), ψ (R.pair.adjoint (κ p) Z.val) = ψ Z.val)
    (hw : ∀ j, F.weight (coordinateTangentMap u (d j)) = ψ (C.rotation (F₀) j).val)
    (x : I → ℝ) (hx : x i.succ < x i.castSucc)
    (he : ∀ (U : q) v, F.value (X.obj.lieAction U.val v) =
      (splitExponent δ x (C.axial hd U.val) + ψ U.val) * F.value v) :
    F.HasBlockFunctional M (q)
      (fun Z ↦ splitExponent δ (x ∘ adjacent i) (C.axial hd Z.val) + ψ Z.val) κ := by
  have hX := C.exchange_traceless_at hd i hA hK κ hfix
  exact F.polar_integral hB u κ hκ hm (W) (H) E E' d
    (C.exchange_derivative hd i u d hrot) quaternionUnit_right quaternionUnit_left
    (fun p ↦ transverse_expansion (hX p))
    (fun p j ↦ transverse_trace (hX p) (E j))
    (fun p ↦ (congrArg Matrix.toBlocks₁₁ (coordinates_of_mem (hX p))).symm)
    (fun p ↦ (congrArg Matrix.toBlocks₂₂ (coordinates_of_mem (hX p))).symm)
    (C.exchange_square_at hd i hA hK κ hfix) Λ h1 hΛ hR
    (polarFunction_stabilizer u κ hκ (W) (H) hmH hmκ)
    (q) (fun U ↦ splitExponent δ x (C.axial hd U.val))
    (fun U ↦ splitExponent δ (x ∘ adjacent i) (C.axial hd U.val)) ψ hi
    (fun j ↦ by rw [hrot,hw]) he (exchange_regular δ x i hx)
    (C.exchange_correction hd i hA hK hB u κ hκ hfix d hrot x)

end ClassicalFPP.SectionEight.StarCoordinates
