import AlgebraicFPP.Symplectic.QuaternionicPair
import AlgebraicFPP.Symplectic.QuaternionicLeviEvaluation
import AlgebraicFPP.Symplectic.AxesMatrixMaps
import AlgebraicFPP.Symplectic.PointProductRegular
import AlgebraicFPP.ProductPresentation

/-! Assembling the compact subgroup of the zero block and the complementary Levi. -/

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

include d in
theorem preserves_blocks {X : M[p,q,ℂ]} {Y : M[r,t,ℂ]} {Z : M[u,v,ℂ]}
    (h : blocks d.equiv ℂ X = fromBlocks Y 0 0 Z) :
    preserves X ↔ preserves Y ∧ preserves Z := by
  unfold preserves
  rw [blocks_symplectic d.equiv h,d.signs.centralizer h]
  exact ⟨fun a ↦ ⟨⟨a.1.1,a.2.1⟩,a.1.2,a.2.2⟩,
    fun a ↦ ⟨⟨a.1.1,a.2.1⟩,a.1.2,a.2.2⟩⟩

include d hQ hV in
/-- The product of compact factors acts by the regular family of
block diagonal matrices with the prescribed ordering of the axes. -/
theorem product_map :
    ∃ f : B →ₐ[ℂ] (S₀), ∀ k : Pt[S₀],
      blocks d.equiv ℂ (leviMatrix Q (toConv (k.ofConv.comp f))) =
        fromBlocks (matrix ((π₀) k).1) 0 0 (leviMatrix V ((π₀) k).2) := by
  let Y : M[r,t,S₀] := (F[r,t]).map (i₁)
  let Z : M[u,v,S₀] := ((F[u,v]).map V.restriction).map (i₂)
  let X := (blocks d.equiv (S₀)).symm (fromBlocks Y 0 0 Z)
  have hx (k : (S₀) →ₐ[ℂ] ℂ) :
      blocks d.equiv ℂ (X.map k) = fromBlocks
        (matrix ((π₀) (toConv k)).1) 0 0 (leviMatrix V ((π₀) (toConv k)).2) := by
    rw [blocks_map,show blocks d.equiv (S₀) X = fromBlocks Y 0 0 Z from
      (blocks d.equiv (S₀)).apply_symm_apply _,map_diagonal_blocks (⇑k) (show k 0 = 0 from k.map_zero),
      matrix_eval,leviMatrix_eval]
    rfl
  have hm (k : (S₀) →ₐ[ℂ] ℂ) : preserves (X.map k) :=
    (d.preserves_blocks (hx k)).mpr ⟨matrix_preserves _,leviMatrix_preserves V _⟩
  have hc (k : (S₀) →ₐ[ℂ] ℂ) : grade w * X.map k = X.map k * grade w :=
    d.grading.join (hx k) (leviMatrix_centralizes V hV _)
  have hs : AlgebraicPointsSeparate (S₀) := (inferInstance : (W₀).Presentation).separates
  obtain ⟨f,hf⟩ := leviMatrix_exists Q hs hQ X hm hc
  refine ⟨f,fun k ↦ ?_⟩
  rw [hf]
  exact hx k.ofConv

end AxisPartition
end ClassicalFPP.SectionFive
