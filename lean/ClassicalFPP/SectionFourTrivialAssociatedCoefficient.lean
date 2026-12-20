import ClassicalFPP.SectionFourTrivialFineWallCompactInclusion
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.SectionFourLemma47StandardModule

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ}

local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "B" a => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation "r" => lemma47SplitCompactComplexRestriction
local notation "L" => lemma47SplitLeviPair
local notation "l" => lemma47OriginalSplitLeviLie n
local notation "K" => (originalSymplecticCartanPair n).algebraicPair

/-- The canonical Lie map between the Levis of two associated flags. -/
def samePartitionLeviHom (source target : Fin n → ℝ)
    (h : ∀ i j : Ax, w target i = w target j ↔ w source i = w source j) :
    (l target) →ₗ⁅ℂ⁆ (l source) :=
  LieSubalgebra.inclusion (le_of_eq (lemma47SplitLeviLie_eq_of_same_partition target source h))

/-- The inducing coefficient on an associated fine flag is the same
module for the common Levi. Its Lie action and its rational compact
coaction are carried along the original inclusions. -/
theorem exists_lemma47AssociatedInducingCoefficient
    (x y : Fin n → ℝ)
    (hpart : ∀ i j : Fin n ⊕ Fin n, w y i = w y j ↔ w x i = w x j)
    (hBx : AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x))
    (Z : PairModule.{0} (lemma47SplitLeviPair x)) :
    ∃ (e : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x) ≃ₐc[ℂ]
        (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y))
      (Z' : PairModule.{0} (lemma47SplitLeviPair y)),
      let q : (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x) →ₐc[ℂ]
          (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y) := e
      let j : (lemma47OriginalSplitLeviLie n y) →ₗ⁅ℂ⁆ (lemma47OriginalSplitLeviLie n x) :=
        samePartitionLeviHom x y hpart
      ∃ F : Z.V ≃ₗ[ℂ] Z'.V,
        q.comp (lemma47SplitCompactComplexRestriction x) = lemma47SplitCompactComplexRestriction y ∧
        (∀ X v, F (Z.action (j X) v) = Z'.action X (F v)) ∧
        Z'.coact.comp F.toLinearMap =
          (TensorProduct.map F.toLinearMap q.toAlgHom.toLinearMap).comp Z.coact := by
  obtain ⟨e, he⟩ := exists_lemma47SplitCompactEquiv_of_same_partition x y
    (fun i j ↦ (hpart i j).symm)
  let q : (B x) →ₐc[ℂ] (B y) := e
  let q' : (B y) →ₐc[ℂ] (B x) := e.symm
  let j : (l y) →ₗ⁅ℂ⁆ (l x) := samePartitionLeviHom x y hpart
  have hBy : AlgebraicPointsSeparate (B y) := by
    intro a b h
    apply e.symm.injective
    apply hBx
    intro k
    exact h (k.comp q'.toAlgHom)
  have hincl (D : AlgebraicGroupLieAlgebra ℂ (B y)) :
      j ((L y).inclusion D) = (L x).inclusion (coordinateTangentMap q D) := by
    apply Subtype.ext
    change (K).inclusion (coordinateTangentMap (r y) D) =
      (K).inclusion (coordinateTangentMap (r x) (coordinateTangentMap q D))
    have hD : coordinateTangentMap (r y) D =
        coordinateTangentMap (r x) (coordinateTangentMap q D) :=
      (congrArg (fun f : _ →ₐc[ℂ] (B y) ↦ coordinateTangentMap f D) he).symm.trans
        (LieHom.congr_fun (coordinateTangentMap_comp (r x) q) D)
    exact congrArg (K).inclusion hD
  have hadj (k : (B y) →ₐ[ℂ] ℂ) (X : l y) :
      j (atPoint k (L y).adjoint X) =
        atPoint (k.comp q.toAlgHom) (L x).adjoint (j X) := by
    apply Subtype.ext
    have hk : (k.comp q.toAlgHom).comp (r x).toAlgHom = k.comp (r y).toAlgHom := by
      rw [AlgHom.comp_assoc, show q.toAlgHom.comp (r x).toAlgHom = (r y).toAlgHom
        from congrArg BialgHom.toAlgHom he]
    have hx := atPoint_natural (k.comp q.toAlgHom)
      (c := (L x).adjoint) (d := (lemma47SplitAmbientPair x).adjoint)
      (l x).incl.toLinearMap (lemma47SplitLeviPair_adjoint x) (j X)
    have hy := atPoint_natural k
      (c := (L y).adjoint) (d := (lemma47SplitAmbientPair y).adjoint)
      (l y).incl.toLinearMap (lemma47SplitLeviPair_adjoint y) X
    change (atPoint k (L y).adjoint X).val =
      (atPoint (k.comp q.toAlgHom) (L x).adjoint (j X)).val
    calc
      _ = atPoint k (lemma47SplitAmbientPair y).adjoint X.val := hy.symm
      _ = atPoint (k.comp (r y).toAlgHom) (K).adjoint X.val :=
        pairCoordinate_corestrict_atPoint (r y) (K).adjoint k X.val
      _ = atPoint ((k.comp q.toAlgHom).comp (r x).toAlgHom) (K).adjoint (j X).val :=
        congrArg (fun k' ↦ atPoint k' (K).adjoint X.val) hk.symm
      _ = atPoint (k.comp q.toAlgHom) (lemma47SplitAmbientPair x).adjoint (j X).val :=
        (pairCoordinate_corestrict_atPoint (r x) (K).adjoint (k.comp q.toAlgHom) (j X).val).symm
      _ = _ := hx
  refine ⟨e, pairCoordinateTransport (L x) (L y) q j hincl hadj hBy Z,
    LinearEquiv.refl ℂ Z.V, he, fun _ _ ↦ rfl, ?_⟩
  change (corestrictRationalComodule q.toCoalgHom Z.coaction).coact.comp LinearMap.id =
    (TensorProduct.map LinearMap.id q.toAlgHom.toLinearMap).comp Z.coact
  rw [LinearMap.comp_id]
  rfl

end ClassicalFPP.SectionFour
