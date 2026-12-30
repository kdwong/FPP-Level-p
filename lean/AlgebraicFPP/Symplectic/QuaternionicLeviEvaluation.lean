import AlgebraicFPP.Symplectic.QuaternionicCentralizerPoint
import AlgebraicFPP.Symplectic.QuaternionicMatrixEvaluation

/-! Regular families of compact symplectic matrices and the grading stabilizer. -/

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

namespace CompactMatrices
variable {w : Fin p ⊕ Fin q → ℝ} {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (Q : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair p q) B)
  [Q.ambientPair.Presentation]

local notation "Pt[" C "]" => WithConv (C →ₐ[ℂ] ℂ)

variable {S : Type} [CommRing S] [Algebra ℂ S]
  (hS : AlgebraicPointsSeparate S)

include hS in
theorem matrix_exists (X : M[p,q,S]) (h : ∀ k : S →ₐ[ℂ] ℂ, preserves (X.map k)) :
    ∃ f : (R[p,q]) →ₐ[ℂ] S, ∀ k : Pt[S], matrix (toConv (k.ofConv.comp f)) = X.map k.ofConv := by
  obtain ⟨f,hf⟩ := eval_of_points hS X h
  refine ⟨f,fun k ↦ ?_⟩
  rw [matrix_eval,← hf]
  rfl

include hS in
/-- A regular family with values in the stabilizer factors through
the defining Hopf quotient of the compact Levi. -/
theorem leviMatrix_exists (hQ : Q.grading.val = H[p,q] w) (X : M[p,q,S])
    (h : ∀ k : S →ₐ[ℂ] ℂ, preserves (X.map k))
    (hc : ∀ k : S →ₐ[ℂ] ℂ, grade w * X.map k = X.map k * grade w) :
    ∃ f : B →ₐ[ℂ] S, ∀ k : Pt[S], leviMatrix Q (toConv (k.ofConv.comp f)) = X.map k.ofConv := by
  obtain ⟨f,hf⟩ := matrix_exists hS X h
  have hn : RingHom.ker Q.restriction.toAlgHom.toRingHom ≤ RingHom.ker f.toRingHom := by
    intro x hx
    change f x = 0
    apply hS
    intro k
    rw [map_zero]
    have hm := (fixes_iff Q hQ (toConv ((toConv k).ofConv.comp f))).mpr (by
      rw [hf (toConv k)]
      exact hc k)
    exact hm hx
  let a := Q.restriction.toAlgHom.liftOfSurjective Q.restriction_surjective f hn
  have ha : a.comp Q.restriction.toAlgHom = f :=
    AlgHom.liftOfSurjective_comp _ _ _ _
  refine ⟨a,fun k ↦ ?_⟩
  change matrix (toConv (k.ofConv.comp (a.comp Q.restriction.toAlgHom))) = _
  rw [ha,hf]

end CompactMatrices
end ClassicalFPP.SectionFive
