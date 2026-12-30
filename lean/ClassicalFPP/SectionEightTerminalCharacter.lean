import ClassicalFPP.SectionEightTerminalInvariant
import AlgebraicFPP.ComplexEndReflection

/-! The last reflection with a determinant character, including its genuine half-integral powers. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "L" => C.defining
local notation "V₀" => ((C.scalarElement : P.k) : 𝔤)


variable (hd : n = 2*(r+1)+δ)
local notation "j₀" => Fin.last r
local notation "a" => planeFirst hd (j₀)
local notation "b" => planeSecond hd (j₀)
local notation "E" => C.splitPositive hd (j₀)
local notation "F" => C.splitNegative hd (j₀)
local notation "T" => ((C.splitCoroot hd (j₀) : P.k) : 𝔤)
local notation "W" => C.splitAxis hd (j₀)
local notation "I₀" => Fin 2 × Fin δ
local notation "E₁" i:arg => C.positivePlane (firstIndex hd i) (extraIndex hd i)
local notation "F₁" i:arg => C.negativePlane (firstIndex hd i) (extraIndex hd i)
local notation "R₀" => C.terminalRow hd
local notation "H₀" j:arg => ((C.splitCoroot hd j : P.k) : 𝔤)
local notation "A₀" j:arg => C.splitAxis hd j
local notation "S₀" => C.blockElement hd terminalHeight
local notation "S" => C.splitElement hd
open RationalComodule Langlands.HarishChandra ABPTV CategoryTheory SectionNine SectionNine.CompactInduction
open WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups CompactHecke
open Signed ComplexRankOne
variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  {R : P.pairCoordinates.Presentation}

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (hB : AlgebraicPointsSeparate B) (u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)
  (κ : (B →ₐ[ℂ] ℂ) → R.K) (hκ : ∀ (p : B →ₐ[ℂ] ℂ) f, p (u f) = R.point (κ p) f)
  (hfix : ∀ p, R.pair.adjoint (κ p) (C.blockElement hd terminalHeight) =
    C.blockElement hd terminalHeight)
  (d : Directions (Fin 2 × Fin δ) → AlgebraicGroupLieAlgebra ℂ B)
  (hrot : ∀ j, P.pairCoordinates.inclusion (coordinateTangentMap u (d j)) =
    (C.terminalRow hd).rotation j)
  {X : HC.{0} R.pair} (c : CharacterCoefficient R X)

include hrot in
theorem terminal_weight (x : Fin (r+1) → ℝ) (t : ℝ)
    (ht : ∀ Y : P.k, X.obj.lieAction Y.val c.vector = C.determinantTrace (t:ℂ) Y.val • c.vector)
    (j : Directions (Fin 2 × Fin δ)) :
    c.weight (coordinateTangentMap u (d j)) = C.precedingExponent hd x t ((R₀).rotation j) := by
  have hy := C.terminal_rotation_mem hd j
  have he := ht ⟨(R₀).rotation j,hy⟩
  change X.obj.lieAction ((R₀).rotation j) c.vector =
    C.determinantTrace (t:ℂ) ((R₀).rotation j) • c.vector at he
  rw [CharacterCoefficient.weight,hrot,he,map_smul,c.normalized,smul_eq_mul,mul_one,
    C.precedingExponent_compact hd x t hy (C.terminal_rotation_central hd j)]

local notation "q" => C.splitParabolic hd

include hA hK hB hκ hfix hrot in
/-- The normalized compact functional for the change of sign of
the last parameter, when that parameter is strictly positive. -/
theorem terminal_character {M : Subgroup R.K} {z : Fin n → ℝ} (D₀ : DiagonalChamber C z)
    (hδ : δ ≤ 1)
    (hm : ∀ m ∈ M, ∀ v, c.value (X.obj.compactAction m v) = c.character m * c.value v)
    (hm₀ : ∀ m ∈ M, R.pair.adjoint m E = E ∧ R.pair.adjoint m F = F)
    (hmκ : ∀ m ∈ M, ∃ u₀ : WithConv (B →ₐ[ℂ] ℂ), κ u₀.ofConv = m)
    (Λ : Module.Dual ℂ B) (h1 : Λ 1 = 1) (hΛ : IsLeftIntegral (toConv Λ))
    (hR : ∀ u₀ : WithConv (B →ₐ[ℂ] ℂ), ∀ b₀,
      Λ (atPoint u₀.ofConv (inferInstance : TauCeti.Comodule ℂ B B) b₀) = Λ b₀)
    (t : ℝ) (ht : |t| ≤ 1/2)
    (hc : ∀ Y : P.k, X.obj.lieAction Y.val c.vector = C.determinantTrace (t:ℂ) Y.val • c.vector)
    (x : Fin (r+1) → ℝ) (hx : 0 < x j₀)
    (he : ∀ (U : q) v, c.value (X.obj.lieAction U.val v) =
      (splitExponent δ x (C.axial hd U.val) + C.residualTrace hd (t:ℂ) U.val) * c.value v) :
    c.HasBlockFunctional M (q)
      (fun Z ↦ splitExponent δ (lastChange x) (C.axial hd Z.val) +
        C.residualTrace hd (t:ℂ) Z.val) κ := by
  have hp (p : B →ₐ[ℂ] ℂ) : atPoint (R.point (κ p)) P.adjoint S₀ = S₀ := by
    rw [show atPoint (R.point (κ p)) P.adjoint = R.pair.adjoint (κ p) from R.adjoint _,hfix]
  have ho (p : B →ₐ[ℂ] ℂ) : (R₀).Orbit (R.pair.adjoint (κ p)) := by
    rw [← R.adjoint]
    exact C.terminal_orbit hd hA hK _ (hp p) hδ
  simp only [← C.terminal_exponent_change hd x t]
  refine (R₀).reflection hB u κ hκ d hrot ho c hm hm₀ hmκ Λ h1 hΛ hR S
    (C.terminal_commutes hd).1 ?_ (C.precedingExponent hd x t) ?_
    (C.terminal_weight hd u d hrot c x t hc) t (x j₀) ht hx ?_
  · intro p Z
    rw [← R.adjoint]
    exact C.terminal_correction hd D₀ hδ (C.terminal_translated hd _ (hp p) Z.property)
  · intro p Z
    rw [← R.adjoint]
    exact C.precedingExponent_invariant hd hA hK _ (hp p) x t Z
  intro Z v
  rw [C.terminal_exponent]
  exact he Z v

end ClassicalFPP.SectionEight.StarCoordinates
