import ClassicalFPP.SectionEightBlockOperators
import ClassicalFPP.SectionEightExchangeFunctional

/-! A normalized adjacent exchange on the induced family. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open RationalComodule Langlands.HarishChandra ABPTV CategoryTheory OrdinaryGrading
open SectionNine Signed Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  {R : P.pairCoordinates.Presentation}

local notation "I" => Fin (r+1)
local notation "q" => C.splitParabolic hd
local notation "M" => stabilizerGroup P (C.splitElement hd) R
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] (K : CompactRealization A)
  (hP : P.AdjointDefinedOverReal)
  (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
variable (t : ℝ)
  (X : (Fin (r+1) → ℝ) → HC.{0} R.pair)
  (F : ∀ x, CharacterCoefficient R (X x))
  (hχ : ∀ x y, (F x).character = (F y).character)
  (hF : ∀ x y, (F x).InducingEvaluation (stabilizerGroup P (C.splitElement hd) R)
    (C.splitParabolic hd) (fun Z ↦ splitExponent δ x (C.axial hd Z.val) +
      C.residualTrace hd (t:ℂ) Z.val) (X y))
  {V : Type} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ R.K V}
  (ε : ℝ) (hs : ε = 1 ∨ ε = -1)
  (e : V ≃ₗ[ℂ] alternating (Index (r+1) δ))
  (he : ∀ x k v, C.exteriorDirection hd ε (e (τ k v)) =
    (F x).character k • R.pair.adjoint k (C.exteriorDirection hd ε (e v)))
  (U : ∀ x, (Fin (r+1) → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap (X x).obj.compactAction)
  (hu : ∀ x z v, (F x).value (U x z v) = areaDual δ z (e v))

local notation "s₀" => (fun x ↦ CharacterCoefficient.vector (F x))
local notation "U₀" => (fun x ↦ planeMaps (U x))

variable (hc : ∀ x, ∀ Y : P.k, (X x).obj.lieAction Y.val (F x).vector =
    C.determinantTrace (t:ℂ) Y.val • (F x).vector)

include hA hK K hP hr hχ hF hs he hu hc in
theorem exchange_operator (x : I → ℝ) (i : Fin r) (hx : x i.succ < x i.castSucc) :
    fixedOnAreas X s₀ U₀ x (x ∘ adjacent i) (fun f ↦ f i.castSucc = f i.succ) :=
  C.block_operator hd hA hK t X F hχ hF ε hs e he U hu x _ (exchangeHeight i)
    (fun j ↦ (exchangeHeight_pos i j).le) _
    (fun f hf ↦ constant_on_exchange i f hf)
    (fun _ _ j h ↦ ((exchangeHeight_pos i j).ne' h).elim)
    (C.exchange_functional hd hA hK K hP hr (F x) (hF x x).compact t (hc x)
      x (hF x x).differential i hx)

end ClassicalFPP.SectionEight.StarCoordinates
