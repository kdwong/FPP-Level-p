import AlgebraicFPP.Symplectic.QuaternionicPartitionProduct

/-! The two diagonal projections on the compact centralizer. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix ClassicalFPP.SectionFour Langlands.RealCoveringGroups
open scoped Classical Matrix TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive
open Axes
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q r t u v : ℕ}
local notation "I[" a "," b "]" => (Fin a ⊕ Fin b)
local notation "D[" a "," b "]" => (I[a,b] ⊕ I[a,b])
local notation "M[" a "," b "," R "]" => Matrix (D[a,b]) (D[a,b]) R
local notation "ε[" a "," b "]" => signaturePlaneSign (Fin a) (Fin b)
private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "g[" a "," b "]" => quaternionicSymplecticRealLie (ε[a,b])
local notation "G[" a "," b "]" => ℂ ⊗[ℝ] (g[a,b])
local notation "P[" a "," b "]" => originalQuaternionicSymplecticCartanPair a b
local notation "E[" a "," b "]" => quaternionicSymplecticComplexification (ε[a,b])
  (signaturePlaneSign_square _ _)
local notation "H[" a "," b "]" => quaternionicDiagonalGrading (ε[a,b])
  (signaturePlaneSign_square _ _)
local notation "K[" a "," b "]" => quaternionicCompactProductCoordinateAlgebra a b
local notation "R[" a "," b "]" => ℂ ⊗[ℝ] (K[a,b])
private local instance (r t : ℕ) : CommRing K[r,t] := inferInstance
private local instance (r t : ℕ) : HopfAlgebra ℝ K[r,t] := inferInstance
open WithConv RationalComodule Langlands.ClassicalAndExceptionalGroups
local notation "L[" a "]" => quaternionicCompactCoordinateAlgebra a
local notation "F[" a "," b "]" => quaternionicCompactProductMatrix a b
local notation "k[" a "," b "]" => quaternionicCompactProductPoints a b
local notation "T[" a "," b "]" => WithConv ((R[a,b]) →ₐ[ℂ] ℂ)
local notation "π[" a "," b "]" => productPointEquiv L[a] L[b]
local notation "O[" a "," b "]" => quaternionicCompactBlockCoordinates (Fin a) (Fin b)
local notation "δ[" a "," b "]" => CoordinateConjugation.complexification (K[a,b])

namespace AxisPartition
open CompactMatrices
variable {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q}
  {w : Fin p ⊕ Fin q → ℝ} {z : Fin u ⊕ Fin v → ℝ} (d : AxisPartition e w z)
variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair p q) B}
  [Q.ambientPair.Presentation]
  {V : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair u v) (ℂ ⊗[ℝ] A)}
  [V.ambientPair.Presentation]
variable (hQ : Q.grading.val = quaternionicDiagonalGrading
    (signaturePlaneSign (Fin p) (Fin q)) (signaturePlaneSign_square _ _) w)
  (hV : V.grading.val = quaternionicDiagonalGrading
    (signaturePlaneSign (Fin u) (Fin v)) (signaturePlaneSign_square _ _) z)

local notation "Pt[" C "]" => WithConv (C →ₐ[ℂ] ℂ)
local notation "C₀" => ℂ ⊗[ℝ] A
local notation "S₀" => ℂ ⊗[ℝ] (K[r,t] ⊗[ℝ] A)
local notation "π₀" => productPointEquiv (K[r,t]) A
local notation "i₁" => productCoordinateInl (K[r,t]) A
local notation "i₂" => productCoordinateInr (K[r,t]) A
local notation "W₁" => (P[r,t]).pairCoordinates
local notation "W₂" => V.leviPair
local notation "W₀" => productPairCoordinates (A₁ := K[r,t]) (A₂ := A) (W₁) (W₂)

include d hQ hV in
/-- The two diagonal blocks give regular maps to the
individual compact groups. Taken together they recover the given action. -/
theorem component_map :
    ∃ g : (S₀) →ₐ[ℂ] B, ∀ k : Pt[B],
      blocks d.equiv ℂ (leviMatrix Q k) =
        fromBlocks (matrix ((π₀) (toConv (k.ofConv.comp g))).1) 0 0
          (leviMatrix V ((π₀) (toConv (k.ofConv.comp g))).2) := by
  let X := blocks d.equiv B ((F[p,q]).map Q.restriction)
  let Y := X.toBlocks₁₁
  let Z := X.toBlocks₂₂
  have hx (k : B →ₐ[ℂ] ℂ) :
      blocks d.equiv ℂ (leviMatrix Q (toConv k)) = fromBlocks (Y.map k) 0 0 (Z.map k) ∧
        grade z * Z.map k = Z.map k * grade z := by
    obtain ⟨y,a,he,ha⟩ := (d.grading.centralizer _).mp
      (leviMatrix_centralizes Q hQ (toConv k))
    have hX : X.map k = fromBlocks y 0 0 a := by
      rw [leviMatrix_eval,blocks_map] at he
      exact he
    have hy : Y.map k = y := congrArg toBlocks₁₁ hX
    have hz : Z.map k = a := congrArg toBlocks₂₂ hX
    rw [hy,hz]
    exact ⟨he,ha⟩
  have hm (k : B →ₐ[ℂ] ℂ) : preserves (Y.map k) ∧ preserves (Z.map k) :=
    (d.preserves_blocks (hx k).1).mp (leviMatrix_preserves Q (toConv k))
  have hs : AlgebraicPointsSeparate B := (inferInstance : Q.leviPair.Presentation).separates
  obtain ⟨f,hf⟩ := matrix_exists hs Y (fun k ↦ (hm k).1)
  obtain ⟨g,hg⟩ := leviMatrix_exists V hs hV Z (fun k ↦ (hm k).2) (fun k ↦ (hx k).2)
  obtain ⟨i,hi⟩ := product_regular_map (K[r,t]) A f g
  refine ⟨i,fun k ↦ ?_⟩
  rw [hi]
  dsimp only
  rw [hf,hg]
  exact (hx k.ofConv).1

end AxisPartition
end ClassicalFPP.SectionFive
