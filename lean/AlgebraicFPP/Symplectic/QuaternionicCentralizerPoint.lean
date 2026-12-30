import AlgebraicFPP.Symplectic.QuaternionicPointMatrix
import AlgebraicFPP.Symplectic.QuaternionicPartitionLie
import AlgebraicFPP.Symplectic.CoordinateStabilizer
import AlgebraicFPP.Symplectic.CompactLeviAtPoint
import AlgebraicFPP.Symplectic.QuaternionicPair
import ClassicalFPP.SectionTenRegularForm
import ClassicalFPP.ParabolicCoordinateConjugation

/-! Compact Levi points are the matrices centralizing the diagonal grading. -/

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

/-- The equation for the stabilizer of the grading in the defining representation. -/
theorem fixes_iff (hQ : Q.grading.val = H[p,q] w) (k : T[p,q]) :
    RingHom.ker Q.restriction.toAlgHom.toRingHom ≤ RingHom.ker k.ofConv.toRingHom ↔
      grade w * matrix k = matrix k * grade w := by
  rw [ParabolicCoordinates.fixes_iff,hQ,← (E[p,q]).injective.eq_iff,Subtype.ext_iff]
  change ((E[p,q]) (atPoint k.ofConv (quaternionicCompactOriginalAdjoint p q)
    (H[p,q] w))).val = ((E[p,q]) (H[p,q] w)).val ↔ _
  rw [quaternionicCompactOriginalAdjoint_atPoint p q k,AxisPartition.grading_matrix]
  change matrix k * grade w * matrix k⁻¹ = grade w ↔ _
  constructor
  · intro h
    have hh := congrArg (fun X ↦ X * matrix k) h
    rw [Matrix.mul_assoc (matrix k * grade w),← matrix_mul,inv_mul_cancel,matrix_one,
      Matrix.mul_one] at hh
    exact hh.symm
  · intro h
    rw [← h,Matrix.mul_assoc,← matrix_mul,mul_inv_cancel,matrix_one,Matrix.mul_one]

/-- The compact Levi acts through its defining matrix on the full space. -/
def leviMatrix (k : Pt[B]) : M[p,q,ℂ] :=
  matrix (pointPullback Q.restriction k)

theorem leviMatrix_eval (k : Pt[B]) :
    leviMatrix Q k = ((F[p,q]).map Q.restriction).map k.ofConv := by
  rw [leviMatrix,matrix_eval]
  rfl

theorem leviMatrix_injective : Function.Injective (leviMatrix Q) := by
  intro a b h
  have he : pointPullback Q.restriction a = pointPullback Q.restriction b :=
    matrix_injective (p := p) (q := q) h
  apply WithConv.ext
  apply AlgHom.ext
  intro x
  obtain ⟨y,rfl⟩ := Q.restriction_surjective x
  exact congrArg (fun k : T[p,q] ↦ k.ofConv y) he

theorem leviMatrix_mul (a b : Pt[B]) :
    leviMatrix Q (a*b) = leviMatrix Q a * leviMatrix Q b := by
  unfold leviMatrix
  rw [map_mul,matrix_mul]

theorem leviMatrix_one : leviMatrix Q 1 = 1 := by
  rw [leviMatrix,map_one,matrix_one]

theorem leviMatrix_conjugation (hP : (P[p,q]).AdjointDefinedOverReal) (a : Pt[B]) :
    leviMatrix Q ((Q.compactLeviCoordinateConjugation hP).point a) =
      star (leviMatrix Q a⁻¹) := by
  unfold leviMatrix
  rw [← SectionTen.conjugate_restriction (δ[p,q]) (Q.compactLeviCoordinateConjugation hP)
      Q.restriction (Q.compactLeviCoordinateConjugation_apply hP),matrix_conjugation,map_inv]

theorem leviMatrix_preserves (a : Pt[B]) : preserves (leviMatrix Q a) :=
  matrix_preserves (pointPullback Q.restriction a)

theorem leviMatrix_centralizes (hQ : Q.grading.val = H[p,q] w) (a : Pt[B]) :
    grade w * leviMatrix Q a = leviMatrix Q a * grade w := by
  apply (fixes_iff Q hQ (pointPullback Q.restriction a)).mp
  intro x hx
  change Q.restriction x = 0 at hx
  change a.ofConv (Q.restriction x) = 0
  rw [hx,map_zero]

theorem leviMatrix_adjoint (a : Pt[B]) (x : Q.l) :
    ((E[p,q]) (atPoint a.ofConv Q.leviPair.adjoint x).val).val =
      leviMatrix Q a * ((E[p,q]) x.val).val * leviMatrix Q a⁻¹ := by
  rw [levi_adjoint_point]
  unfold leviMatrix
  rw [map_inv]
  exact quaternionicCompactOriginalAdjoint_atPoint p q (pointPullback Q.restriction a) x.val

end CompactMatrices
end ClassicalFPP.SectionFive
