import ClassicalFPP.SectionFourTrivialEndLowestNormalization
import ClassicalFPP.SectionFourTrivialEndResidualColumn
import ClassicalFPP.SectionFourTrivialPrescribedWallPointLift
import ClassicalFPP.SectionFourTrivialPrescribedWallEvaluationSeparation
import ClassicalFPP.SectionFourTrivialPrescribedWallEvaluationCovariance
import ClassicalFPP.SectionFourTrivialPrescribedWallInjectivity
import ClassicalFPP.SectionFourTrivialPrescribedEndEvaluations
import ClassicalFPP.SectionFourTrivialPrescribedEndTarget
import ClassicalFPP.SectionFourTrivialEndReflectionCoefficient
import ClassicalFPP.SectionFourTrivialEndReflectionPoints
import ClassicalFPP.SectionFourTrivialPrescribedWallConstituents
import ClassicalFPP.SectionFourTrivialEndPointCovariance
import ClassicalFPP.SectionFourTrivialEndTensorTransition

noncomputable section

set_option quotPrecheck false

open CategoryTheory Matrix Representation WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SplitSymplecticEnd
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp
private local instance (s : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_complexification

set_option maxHeartbeats 850000 in
theorem endNativeBlockCoordinate_eq_of_zeroExtensions
    {m n : ℕ} {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (e : Fin m ⊕ D ≃ Fin n) (f : Fin m ⊕ E ≃ Fin n)
    (h : ∀ M : Matrix (Fin m) (Fin m) ℂ, exchangeBlockMatrix e M = exchangeBlockMatrix f M) :
    lemma47NativeBlockCoordinate e = lemma47NativeBlockCoordinate f := by
  apply BialgHom.ext
  intro z
  apply compactCoordinateAlgebraicPointsSeparate m
  intro p
  let M := ((originalNativeSymplecticMatrixCoordinates m).points (toConv p)).val
  have hExtend {D : Type} [Fintype D] [DecidableEq D] (k : Fin m ⊕ D ≃ Fin n) :
      Matrix.reindex k k (Matrix.fromBlocks M 0 0 (1 : Matrix D D ℂ)) =
        exchangeBlockMatrix k (M - 1) + 1 := by
    let reindexing := Matrix.reindexAlgEquiv ℂ ℂ k
    change reindexing _ = reindexing (Matrix.fromBlocks (M - 1) 0 0 (0 : Matrix D D ℂ)) + 1
    have hBlocks : Matrix.fromBlocks (M - 1) 0 0 (0 : Matrix D D ℂ) + 1 =
        Matrix.fromBlocks M 0 0 (1 : Matrix D D ℂ) := by
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
      simp
    let zeroExtension := Matrix.fromBlocks (M - 1) 0 0 (0 : Matrix D D ℂ)
    calc
      reindexing (Matrix.fromBlocks M 0 0 (1 : Matrix D D ℂ)) =
          reindexing (zeroExtension + 1) := congrArg reindexing hBlocks.symm
      _ = reindexing zeroExtension + reindexing 1 := map_add reindexing _ _
      _ = _ := congrArg (fun X₀ ↦ reindexing zeroExtension + X₀) (map_one reindexing)
  let nativePoints := (originalNativeSymplecticMatrixCoordinates n).points
  have hNative {D : Type} [Fintype D] [DecidableEq D] (k : Fin m ⊕ D ≃ Fin n) :
      (nativePoints (toConv (p.comp (lemma47NativeBlockCoordinate k).toAlgHom))).val =
        Matrix.reindex k k (Matrix.fromBlocks M 0 0 (1 : Matrix D D ℂ)) := by
    let reindexing := Matrix.reindexAlgEquiv ℂ ℂ k
    calc
      _ = reindexing (reindexing.symm (nativePoints (toConv (p.comp (lemma47NativeBlockCoordinate k).toAlgHom))).val) :=
        (reindexing.apply_symm_apply _).symm
      _ = _ := congrArg reindexing (lemma47NativeBlockCoordinate_atPoint k (toConv p))
  have hp : toConv (p.comp (lemma47NativeBlockCoordinate e).toAlgHom) =
      toConv (p.comp (lemma47NativeBlockCoordinate f).toAlgHom) := by
    apply lemma47NativePoint_injective n
    apply Units.ext
    exact (hNative e).trans ((hExtend e).trans
      ((congrArg (fun M ↦ M + 1) (h (M - 1))).trans ((hExtend f).symm.trans (hNative f).symm)))
  exact DFunLike.congr_fun (congrArg WithConv.ofConv hp) z

theorem pointMorphism_apply_eq_linearMap
    {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] {X Y : Representations.{0} P} (T : X ⟶ Y) (z : X.V) :
    restrictMorphismToAllPoints T z = Representations.linearMap T z :=
  rfl

private theorem endRestriction_irreducible_of_section
    {B K U : Type} [CommRing B] [HopfAlgebra ℂ B] [Group K]
    [AddCommGroup U] [Module ℂ U]
    (projection : K →* WithConv (B →ₐ[ℂ] ℂ))
    (sectionPoint : WithConv (B →ₐ[ℂ] ℂ) →* K)
    (hSection : ∀ p, projection (sectionPoint p) = p)
    (hSep : AlgebraicPointsSeparate B) (coaction : TauCeti.Comodule ℂ B U)
    (hSimple : letI := coaction
      Nontrivial U ∧ ∀ W : TauCeti.Subcomodule ℂ B U, W = ⊥ ∨ W = ⊤) :
    Representation.IsIrreducible ((pointRepresentation coaction).comp projection) := by
  have hSeparating : SeparatingPointFamily (fun p : K ↦ (projection p).ofConv) := by
    intro a b h
    apply hSep
    intro q
    have hq := h (sectionPoint (toConv q))
    change (projection (sectionPoint (toConv q))).ofConv a =
      (projection (sectionPoint (toConv q))).ofConv b at hq
    rw [hSection] at hq
    exact hq
  exact restriction_irreducible projection hSeparating coaction hSimple

set_option maxHeartbeats 2000000 in
theorem endNativeTensorQuotient_of_section {m : ℕ} {K : Type} [Group K]
    (A : ℕ)
    (projection : K →* WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (m + 1)) →ₐ[ℂ] ℂ))
    (sectionPoint : WithConv ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (m + 1)) →ₐ[ℂ] ℂ) →* K)
    (hSection : ∀ p, projection (sectionPoint p) = p)
    (τ₀ τ₁ : Representation ℂ K (Fin (m + 1) → ℂ))
    (hLower : τ₀ = (pointRepresentation (endNativeCompactType (m := m) A false)).comp projection)
    (α : Representation ℂ K (symmetricMatrices (Fin (m + 1))))
    (G H : K → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hGH : ∀ p, G p * H p = 1)
    (hSource : ∀ p w, τ₀ p w = (G p).det ^ A • ((H p).transpose *ᵥ w))
    (hTarget : ∀ p w, τ₁ p w = (G p).det ^ A • (G p *ᵥ w))
    (hα : ∀ p B, α p B = symmetricCongruence (G p) B) :
    ∃ F : (α.dual.tprod τ₁).IntertwiningMap τ₀, Function.Surjective F := by
  classical
  letI : IsIrreducible τ₀ := by
    rw [hLower]
    exact endRestriction_irreducible_of_section (K := K) (U := Fin (m + 1) → ℂ)
      projection sectionPoint hSection (compactCoordinateAlgebraicPointsSeparate (m + 1))
      (endNativeCompactType (m := m) A false) (endNativeCompactType_simple (m := m) A false)
  exact endSource_compactTensorQuotient (I := Fin (m + 1)) (K := K) A τ₀ τ₁ α G H
    hGH hSource hTarget hα

theorem endDiagonal_blocks {I J X : Type} [DecidableEq I] [DecidableEq J] [DecidableEq X]
    (f : I ⊕ J ≃ X) (d : X → ℂ) (hd : ∀ j, d (f (.inr j)) = 1) :
    (Matrix.diagonal d).submatrix f f = Matrix.fromBlocks
      ((Matrix.diagonal d).submatrix (f ∘ Sum.inl) (f ∘ Sum.inl)) 0 0 (1 : Matrix J J ℂ) := by
  ext (i | i) (j | j) <;>
    simp [Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.one_apply, f.injective.eq_iff, hd]

end ClassicalFPP.SectionFour
