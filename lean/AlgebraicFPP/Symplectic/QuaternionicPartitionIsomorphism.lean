import AlgebraicFPP.Symplectic.QuaternionicPartitionComponents

/-! The compact Levi is the algebraic direct product of the two compact factors. -/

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

/-- The isomorphism identifies the full defining representation
with the sum of the two defining representations. -/
def IsProduct (φ : B ≃ₐc[ℂ] (S₀)) : Prop :=
  ∀ k : Pt[S₀], blocks d.equiv ℂ (leviMatrix Q (pointPullback (C := B) (D := S₀) (F := ℂ) φ.toBialgHom k)) =
    fromBlocks (matrix ((π₀) k).1) 0 0 (leviMatrix V ((π₀) k).2)

theorem product_injective {a b : Pt[S₀]}
    (h : fromBlocks (matrix ((π₀) a).1) 0 0 (leviMatrix V ((π₀) a).2) =
      fromBlocks (matrix ((π₀) b).1) 0 0 (leviMatrix V ((π₀) b).2)) : a = b := by
  apply (π₀).injective
  exact Prod.ext (matrix_injective (congrArg toBlocks₁₁ h))
    (leviMatrix_injective V (congrArg toBlocks₂₂ h))

include d hQ hV in
theorem product_equiv :
    ∃ φ : B ≃ₐc[ℂ] (S₀), d.IsProduct (Q := Q) (V := V) φ := by
  obtain ⟨f,hf⟩ := d.product_map hQ hV
  obtain ⟨g,hg⟩ := d.component_map hQ hV
  let a : Pt[S₀] → Pt[B] := fun k ↦ toConv (k.ofConv.comp f)
  let b : Pt[B] → Pt[S₀] := fun k ↦ toConv (k.ofConv.comp g)
  have h₁ : Function.LeftInverse b a := by
    intro k
    exact product_injective (r := r) (t := t) (V := V) ((hg (a k)).symm.trans (hf k))
  have h₂ : Function.RightInverse b a := by
    intro k
    exact leviMatrix_injective Q ((blocks d.equiv ℂ).injective ((hf (b k)).trans (hg k).symm))
  have hm (x y : Pt[S₀]) : a (x*y) = a x * a y := by
    apply leviMatrix_injective Q
    apply (blocks d.equiv ℂ).injective
    unfold a
    rw [leviMatrix_mul,map_mul,hf,hf,hf,map_mul,Prod.fst_mul,Prod.snd_mul,
      matrix_mul,leviMatrix_mul,mul_diagonal_blocks]
  have hs : AlgebraicPointsSeparate (S₀) := (inferInstance : (W₀).Presentation).separates
  have hb : AlgebraicPointsSeparate B := (inferInstance : Q.leviPair.Presentation).separates
  obtain ⟨φ,hφ⟩ := equiv_of_regular_inverse (C := B) (D := S₀) hb hs f g a b
    (fun _ ↦ rfl) (fun _ ↦ rfl) h₁ h₂ hm
  refine ⟨φ,fun k ↦ ?_⟩
  rw [hφ]
  exact hf k

end AxisPartition
end ClassicalFPP.SectionFive
