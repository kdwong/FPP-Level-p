import ClassicalFPP.SectionEightPlaneSymbols
import ClassicalFPP.TraceCovariantCharacter
import ClassicalFPP.ShiftedAlternantMatrix
import ClassicalFPP.RationalCompactGKModule

/-! Coordinates of the odd covariants in an exterior multiplicity space. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing


open CategoryTheory Langlands.HarishChandra 
open DualTraceFamilies ShiftedAlternant
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*(r+1) + δ)
  (R : P.pairCoordinates.Presentation)
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  {W : Type} [AddCommGroup W] [Module ℂ W] {τ : Representation ℂ R.K W}

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "I" => Fin (r+1)
local notation "l" => Fin.last r


include hK in
theorem plane_covariant_coordinates
    (M : HC.{0} R.pair) (s : M.obj.V)
    (ψ : R.K → ℂ) (hs : ∀ k, M.obj.compactAction k s = ψ k • s)
    (X : W →ₗ[ℂ] 𝔤) (hX : ∀ k v, X (τ k v) = ψ k • R.pair.adjoint k (X v))
    (T : (I → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap M.obj.compactAction)
    (b : M.obj.V →ₗ[ℂ] ℂ) (e : I → W) (hb : ∀ z i, b (T z (e i)) = z i)
    (ε : ℝ) (he : ∀ i, X (e i) = if ε = 1 then C.splitPositive hd i else C.splitNegative hd i)
    (K : J × J → 𝔤) (c w : J × J → ℂ) (x : I → ℝ)
    (h₁ : b s = 1) (hk : ∀ i, M.obj.lieAction (K i) s = w i • s)
    (hp : ∀ i v, b (M.obj.lieAction (C.planeFamilies.b i - K i) v) =
      (c i - w i + tracePair C.defining (direction (C.axialDirection hd)
        (fun j ↦ (x j : ℂ))) (C.planeFamilies.b i)) * b v)
    (j : I) (v : W) :
    T (fun i ↦ matrixAt (C.planePolynomial hd K c ε) x i j) v =
      C.planeFamilies.power M.obj.lieAction (2*j.val+1) (C.defining (X v)) s := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  have ht := C.planeFamilies.coordinates R hK τ M s ψ hs X hX T b e hb
    (C.axialDirection hd) K c w (fun k ↦ (x k : ℂ)) h₁ hk hp (2*j.val+1) v
  simp only [he] at ht
  exact ht

end ClassicalFPP.SectionEight.StarCoordinates
