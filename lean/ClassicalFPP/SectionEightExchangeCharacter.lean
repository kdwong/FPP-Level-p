import ClassicalFPP.SectionEightExchangeIntegral
import ClassicalFPP.SectionEightResidualTrace

/-! The determinant character in the exchange integral. -/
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
variable {X : HC.{0} R.pair} (F : CharacterCoefficient R X) (t : ℂ)

include hrot in
theorem weight_on_rotation
    (ht : ∀ Y : P.k, X.obj.lieAction Y.val F.vector = C.determinantTrace t Y.val • F.vector)
    (j : Fin 4) :
    F.weight (coordinateTangentMap u (d j)) = C.residualTrace hd t (C.rotation (F₀) j).val := by
  have he := C.residualTrace_eq hd t (exchangeHeight i) (exchangeHeight_pos i)
    (C.exchange_rotation hd i j)
  rw [CharacterCoefficient.weight,hrot,ht,map_smul,F.normalized,smul_eq_mul,mul_one,he]

include hA hK hB hκ hfix hrot in
/-- The character is allowed to be genuine. Its compact differential is
the determinant differential with the prescribed exponent $t$. -/
theorem exchange_character {M : Subgroup R.K}
    (hm : ∀ m ∈ M, ∀ v, F.value (X.obj.compactAction m v) = F.character m * F.value v)
    (hmH : ∀ m ∈ M, R.pair.adjoint m (H) = H)
    (hmκ : ∀ m ∈ M, ∃ a : WithConv (B →ₐ[ℂ] ℂ), κ a.ofConv = m)
    (Λ : Module.Dual ℂ B) (h1 : Λ 1 = 1) (hΛ : IsLeftIntegral (toConv Λ))
    (hR : ∀ a : WithConv (B →ₐ[ℂ] ℂ), ∀ b,
      Λ (atPoint a.ofConv (inferInstance : TauCeti.Comodule ℂ B B) b) = Λ b)
    (ht : ∀ Y : P.k, X.obj.lieAction Y.val F.vector = C.determinantTrace t Y.val • F.vector)
    (x : I → ℝ) (hx : x i.succ < x i.castSucc)
    (he : ∀ (U : q) v, F.value (X.obj.lieAction U.val v) =
      (splitExponent δ x (C.axial hd U.val) + C.residualTrace hd t U.val) * F.value v) :
    F.HasBlockFunctional M (q)
      (fun Z ↦ splitExponent δ (x ∘ adjacent i) (C.axial hd Z.val) +
        C.residualTrace hd t Z.val) κ := by
  refine C.exchange_integral hd i hA hK hB u κ hκ hfix d hrot F hm hmH hmκ Λ h1 hΛ hR
    (C.residualTrace hd t) ?_ (C.weight_on_rotation hd i u d hrot F t ht) x hx he
  intro p Z
  rw [← show atPoint (R.point (κ p)) P.adjoint = R.pair.adjoint (κ p) from R.adjoint _]
  exact C.residualTrace_invariant hd t (exchangeHeight i) (exchangeHeight_pos i)
    hA hK (R.point (κ p)) (C.exchange_fixed_at hd i κ hfix p) Z.val

end ClassicalFPP.SectionEight.StarCoordinates
