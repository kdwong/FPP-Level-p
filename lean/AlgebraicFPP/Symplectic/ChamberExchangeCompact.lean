import AlgebraicFPP.Symplectic.ChamberTensorTangent
import AlgebraicFPP.Symplectic.ChamberExchangeUnits
import ClassicalFPP.SectionFiveExchangeAmbientGeometry

/-! The two compact projections of a conjugated exchange plane. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {s m : ℕ}

abbrev exchangeChamberCompact (m : ℕ) (a : QuaternionicOrdinaryChamber s) (e : Fin 2 ↪ Fin s) :=
  ((chamberPullbackCompact m) a).comp
    ((quaternionicCompactProductDefiningLieEquiv (s + m) s).toLieHom.comp
      (exchangeAmbientCompactTangent s m e))

theorem hExchangeChamberCompact_original (a : QuaternionicOrdinaryChamber s)
    (e : Fin 2 ↪ Fin s) (π : Equiv.Perm (Fin 2)) (X : exchangeLie) :
    let b := (π.toEmbedding.trans e).trans a.1.symm.toEmbedding
    (exchangeChamberCompact m) a e (symplecticCoordinateLieEquiv π X) =
      (exchangePlaneLeviLieHom (b.trans (Fin.castAddEmb m)) (X, 0),
        exchangePlaneLeviLieHom b (X, 0)) := by
  intro b
  let f := π.toEmbedding.trans e
  let X₀ := symplecticCoordinateLieEquiv π X
  have hExtendPositive (e : Fin 2 ↪ Fin s) (Y : exchangeLie) :
      quaternionicCompactLinePositiveHom s m (exchangePlaneLeviLieHom e (Y, 0)) =
        exchangePlaneLeviLieHom (e.trans (Fin.castAddEmb m)) (Y, 0) := by
    let E₀ : Fin s ⊕ Fin m ≃ Fin (s + m) := finSumFinEquiv
    let f := e.trans (Fin.castAddEmb m)
    apply Subtype.ext
    change exchangeCoordinateExtension E₀ (exchangeCoordinateExtension (exchangePlaneIndexEquiv e) Y.val) = exchangeCoordinateExtension (exchangePlaneIndexEquiv f) Y.val
    apply hExchangeMatrixUnits ((exchangeCoordinateExtension E₀).comp (exchangeCoordinateExtension (exchangePlaneIndexEquiv e))) (exchangeCoordinateExtension (exchangePlaneIndexEquiv f)) _ Y.val
    intro i j c
    change exchangeCoordinateExtension E₀ (exchangeCoordinateExtension (exchangePlaneIndexEquiv e) (Matrix.single i j c)) =
      exchangeCoordinateExtension (exchangePlaneIndexEquiv f) (Matrix.single i j c)
    simp only [hExchangeExtensionSingle]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [E₀, f, exchangePlaneIndexEquiv_left]
  have hRelabel : exchangePlaneLeviLieHom e (X₀, 0) = exchangePlaneLeviLieHom f (X, 0) := by
    apply Subtype.ext
    change exchangeCoordinateExtension (exchangePlaneIndexEquiv e) (symplecticCoordinateReindex π X.val) =
      exchangeCoordinateExtension (exchangePlaneIndexEquiv f) X.val
    apply hExchangeMatrixUnits ((exchangeCoordinateExtension (exchangePlaneIndexEquiv e)).comp (symplecticCoordinateReindex π).toLinearMap)
      (exchangeCoordinateExtension (exchangePlaneIndexEquiv f)) _ X.val
    intro i j c
    change exchangeCoordinateExtension (exchangePlaneIndexEquiv e)
      (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.sumCongr π π) (Matrix.single i j c)) =
      exchangeCoordinateExtension (exchangePlaneIndexEquiv f) (Matrix.single i j c)
    rw [hExchangeReindexSingle, hExchangeExtensionSingle, hExchangeExtensionSingle]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [f, exchangePlaneIndexEquiv_left]
  have hSignComm (π : Equiv.Perm (Fin s)) (Y : LieAlgebra.Symplectic.sp (Fin s) ℂ) :
      symplecticCoordinateLieEquiv π (exchangeSignLieEquiv (Fin s) Y) =
        exchangeSignLieEquiv (Fin s) (symplecticCoordinateLieEquiv π Y) := by
    have hD : symplecticCoordinateReindex π (symplecticSignMatrix (Fin s) ℂ) =
        symplecticSignMatrix (Fin s) ℂ := by
      ext (i | i) (j | j) <;>
        simp [symplecticCoordinateReindex, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
          symplecticSignMatrix, Matrix.one_apply]
    apply Subtype.ext
    simp only [exchangeSignLieEquiv_val, symplecticCoordinateLieEquiv_val, map_mul, hD]
  have hSignTwice (Y : LieAlgebra.Symplectic.sp (Fin s) ℂ) :
      exchangeSignLieEquiv (Fin s) (exchangeSignLieEquiv (Fin s) Y) = Y := by
    let D := symplecticSignMatrix (Fin s) ℂ
    apply Subtype.ext
    simp only [exchangeSignLieEquiv_val]
    change D * (D * Y.val * D) * D = Y.val
    calc
      _ = (D * D) * Y.val * (D * D) := by noncomm_ring
      _ = _ := by simp only [D, symplecticSignMatrix_square, one_mul, mul_one]
  let Y := exchangePlaneLeviLieHom e (X₀, 0)
  have hPair : quaternionicCompactProductDefiningLieEquiv (s + m) s
      (exchangeAmbientCompactTangent s m e X₀) =
        (quaternionicCompactLinePositiveHom s m Y, exchangeSignLieEquiv (Fin s) Y) := by
    change quaternionicCompactProductDefiningLieEquiv (s + m) s
      ((quaternionicCompactProductDefiningLieEquiv (s + m) s).symm
        (quaternionicCompactLinePositiveHom s m Y, exchangeSignLieEquiv (Fin s) Y)) = _
    exact LieEquiv.apply_symm_apply _ _
  have hEmbeddings : (f.trans (Fin.castAddEmb m)).trans
      ((positiveChamberPermutation m) a).symm.toEmbedding = b.trans (Fin.castAddEmb m) := by
    apply Function.Embedding.ext
    intro j
    apply ((positiveChamberPermutation m) a).injective
    change (positiveChamberPermutation m) a (((positiveChamberPermutation m) a).symm ((f j).castAdd m)) =
      (positiveChamberPermutation m) a ((a.1.symm (f j)).castAdd m)
    rw [Equiv.apply_symm_apply, hPositiveChamberPermutationLine, Equiv.apply_symm_apply]
  change (chamberPullbackCompact m) a (quaternionicCompactProductDefiningLieEquiv (s + m) s
    (exchangeAmbientCompactTangent s m e X₀)) = _
  rw [hPair]
  apply Prod.ext
  · change (symplecticCoordinateLieEquiv ((positiveChamberPermutation m) a)).symm
        (quaternionicCompactLinePositiveHom s m (exchangePlaneLeviLieHom e (X₀, 0))) =
        exchangePlaneLeviLieHom (b.trans (Fin.castAddEmb m)) (X, 0)
    rw [hRelabel, hExtendPositive, ← hEmbeddings]
    exact ((symplecticCoordinateLieEquiv ((positiveChamberPermutation m) a)).symm_apply_eq).2
      (hExchangePlaneLeviReindex ((positiveChamberPermutation m) a) (f.trans (Fin.castAddEmb m)) X).symm
  · change exchangeSignLieEquiv (Fin s) ((symplecticCoordinateLieEquiv a.1).symm
        (exchangeSignLieEquiv (Fin s) Y)) = exchangePlaneLeviLieHom b (X, 0)
    apply (symplecticCoordinateLieEquiv a.1).injective
    change symplecticCoordinateLieEquiv a.1 (exchangeSignLieEquiv (Fin s)
      ((symplecticCoordinateLieEquiv a.1).symm (exchangeSignLieEquiv (Fin s) Y))) =
        symplecticCoordinateLieEquiv a.1 (exchangePlaneLeviLieHom b (X, 0))
    rw [hSignComm, LieEquiv.apply_symm_apply, hSignTwice]
    change exchangePlaneLeviLieHom e (X₀, 0) = _
    rw [hRelabel]
    exact (hExchangePlaneLeviReindex a.1 f X).symm

end ClassicalFPP.SectionFive.Chamber
