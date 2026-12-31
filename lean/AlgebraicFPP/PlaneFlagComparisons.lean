import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFlags
import AlgebraicFPP.PlaneMovingTest
import AlgebraicFPP.PlaneOuterTest
import AlgebraicFPP.SpinCompactFinite

/-! Local tests in the full induction give the comparisons on the moving walls. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 705000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {r : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {M : GKCoordinates B m} [M.Presentation] (Z : Representations.{0} M)
  {U : Type} [AddCommGroup U] [Module ℂ U] (ν ξ : Dual ℂ U) {μ τ : CompactType A}
  (K : ABPTV.CompactRealization A)


attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700


namespace PlaneFlags
open SectionFive PlaneInduction
variable (F : PlaneFlags P M U r)
  (C : CompactCoordinates K.complexPoints (typeAt K.complexPoints τ) (F.member Z ν ξ))

local notation "Idx" => Fin r ⊕ Fin r
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "ax" => (Sum.elim id id : Idx → Fin r)

theorem dimensions (a b : Grade r) :
    finrank ℂ (C.W a) = finrank ℂ (C.W b) := by
  let _ := (F.member Z ν ξ origin a).coaction
  let _ := (F.member Z ν ξ origin b).coaction
  obtain ⟨f,hf,_⟩ := (F.flag a).compact_change_order (F.flag b) P.preservesBracket
    (F.character ν ξ a origin) (F.character ν ξ b origin) Z
    (F.compact a b) (F.meets a) (F.meets b) ((F.split a).compact_trivial _) ((F.split b).compact_trivial _)
  let E := pointEquivOfBijectiveRationalHom K.complexPoints
    (F.member Z ν ξ origin a).coaction (F.member Z ν ξ origin b).coaction f hf
  exact (((C.identify origin a).symm.trans (multiplicityPostEquiv _ E)).trans
    (C.identify origin b)).finrank_eq

variable {l : Fin r → ℕ} {x : Fin r → ℝ} {h : ℝ} {j : Fin r} {m₀ : ℕ}
    (L : AlgebraicKnappSteinFamily (F.member Z ν ξ))
local notation "I₀" => moving l x h
local notation "par" => SignedOrder.line x (I₀)

theorem compares (pl : Planes m₀ l x h)
    (reg : ∀ t a b, Forward (par t) a b → L.regular t a b)
    (ex : ∀ t a b (f : Forward (par t) a b), SignedOrder.Adjacent a b →
      ∀ p q, Crosses a b p q → ∀ i k, i ≠ k → l k ≤ l i →
      (ax p = i ∧ ax q = k ∨ ax p = k ∧ ax q = i) →
      PlaneExchange.Crossing l x h t.val i k (w (par t) q - w (par t) p) →
      Detects τ.action (L.operator t a b (reg t a b f)))
    (en : ∀ t a b (f : Forward (par t) a b), SignedOrder.Adjacent a b →
      ∀ i ∈ I₀, Crosses a b (Sum.inr i) (Sum.inl i) →
      (l i : ℝ)/2 < x i + t.val → Detects τ.action (L.operator t a b (reg t a b f))) :
    PlaneComparisons l j (I₀) (C.operators (e := par) L reg) := by
  right
  apply moving_of_local pl _ (F.dimensions Z ν ξ K C)
  · intro t a b f adj p q hc i k hd hl ho hy
    exact PlaneInduction.transition K.complexPoints K.separating τ.action C
      (L.operator t a b (reg t a b f)) (ex t a b f adj p q hc i k hd hl ho hy)
  intro t a b f adj i hi hc hy
  exact PlaneInduction.transition K.complexPoints K.separating τ.action C
    (L.operator t a b (reg t a b f)) (en t a b f adj i hi hc hy)

#print axioms compares
end PlaneFlags
end ClassicalFPP.SectionSeven
