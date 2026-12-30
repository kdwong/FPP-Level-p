import ClassicalFPP.SectionEightExchangeOperator
import ClassicalFPP.SectionEightTerminalOperator

/-! Normalized intertwiners for arbitrary signed permutations of a dominant inducing parameter. -/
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

open PlaneOperators
variable (hc : ∀ x, ∀ Y : P.k, (X x).obj.lieAction Y.val (F x).vector =
    C.determinantTrace (t:ℂ) Y.val • (F x).vector)

include hA hK K hP hr hχ hF hs he hu hc in
theorem signed_operators {z : Fin n → ℝ} (D₀ : DiagonalChamber C z)
    (hδ : δ ≤ 1) (ht : |t| ≤ 1/2)
    (ha : ∀ x v, (X x).obj.lieAction (C.exteriorDirection hd ε (e v)) (F x).vector =
      areaMap (planeMaps (U x)) (planeCoefficients (1/2 + δ + ε*t) x) v)
    {ξ : I → ℝ} (hξ : Antitone ξ) (hn : ∀ j, 0 ≤ ξ j) (w : Signed r) :
    ∃ p : X ξ ⟶ X (act w ξ), GK.linear p.hom (F ξ).vector = (F (act w ξ)).vector ∧
      AreaFactorization ξ (1/2 + δ + ε*t) 1 (planeMaps (U ξ)) w _ p
        (planeMaps (U (act w ξ))) := by
  refine normalized_product X s₀ U₀ hξ hn (fun v ↦ C.exteriorDirection hd ε (e v))
    (fun a ↦ ha _) ?_ ?_ w
  · intro a i hi
    rw [swap_act]
    have hh : (act a ξ ∘ adjacent i) i.succ < (act a ξ ∘ adjacent i) i.castSucc := by
      simpa only [Function.comp_apply,adjacent,Equiv.swap_apply_left,Equiv.swap_apply_right] using hi
    have h := C.exchange_operator hd hA hK K hP hr t X F hχ hF ε hs e he U hu hc
      _ i hh
    rw [show (act a ξ ∘ adjacent i) ∘ adjacent i = act a ξ by
      funext j; simp [adjacent]] at h
    exact h
  intro a hi
  rw [flip_act]
  have hh : 0 < lastChange (act a ξ) (Fin.last r) := by
    simpa [lastChange] using hi
  have h := C.terminal_operator hd hA hK K hP hr t X F hχ hF ε hs e he U hu hc
    D₀ hδ ht _ hh
  rw [lastChange_twice] at h
  exact h

end ClassicalFPP.SectionEight.StarCoordinates
