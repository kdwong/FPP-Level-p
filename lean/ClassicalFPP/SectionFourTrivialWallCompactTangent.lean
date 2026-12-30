import ClassicalFPP.SectionFourTrivialWallCompactTangentCoordinates

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n r : ℕ} {I : Type} [Fintype I] [DecidableEq I]

local notation "B" y => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y
local notation "L" y => lemma47SplitLeviPair y
local notation "l" y => lemma47OriginalSplitLeviLie n y
local notation "c" y => lemma47SplitCompactComplexRestriction y
local notation "M" => symplecticComplexification (I := Fin n)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

private theorem exists_wallPhaseBlockPoint
    {G : Type} [Fintype G] [DecidableEq G] (lab : Fin n → G) (ε : Fin n → Bool)
    (Q : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hQ : Q.val ∈ matrixBlockLie lab) (hQ' : (Q⁻¹).val ∈ matrixBlockLie lab) :
    ∃ b : matrixBlockPoints lab,
      (Q * matrixBlockPointsEmbedding lab b).val =
        Matrix.diagonal (fun j : Fin n ↦ if ε j then Complex.I else 1) ∧
      ((Q * matrixBlockPointsEmbedding lab b)⁻¹).val =
        Matrix.diagonal (fun j : Fin n ↦ if ε j then -Complex.I else 1) := by
  let Z := Matrix.diagonal (fun j : Fin n ↦ if ε j then Complex.I else 1)
  let Z' := Matrix.diagonal (fun j : Fin n ↦ if ε j then -Complex.I else 1)
  have hZ : Z * Z' = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      cases hi : ε i <;> simp [hi]
    · simp [h]
  let z : Matrix.GeneralLinearGroup (Fin n) ℂ := ⟨Z,Z',hZ,mul_eq_one_comm.mp hZ⟩
  have hz : z.val ∈ matrixBlockLie lab := by
    intro i j h
    exact Matrix.diagonal_apply_ne _ (fun he ↦ h (congrArg lab he))
  have hz' : (z⁻¹).val ∈ matrixBlockLie lab := by
    intro i j h
    exact Matrix.diagonal_apply_ne _ (fun he ↦ h (congrArg lab he))
  obtain ⟨q,hq⟩ := matrixBlockPointsEmbedding_of_supported lab Q hQ hQ'
  obtain ⟨p,hp⟩ := matrixBlockPointsEmbedding_of_supported lab z hz hz'
  let b := q⁻¹ * p
  let blockPoint := matrixBlockPointsEmbedding lab b
  have hB : Q * blockPoint = z := by
    change Q * matrixBlockPointsEmbedding lab (q⁻¹ * p) = z
    rw [map_mul, map_inv, hq, hp, ← mul_assoc, mul_inv_cancel, one_mul]
  exact ⟨b, congrArg (fun T : Matrix.GeneralLinearGroup (Fin n) ℂ ↦ T.val) hB,
    congrArg (fun T : Matrix.GeneralLinearGroup (Fin n) ℂ ↦ (T⁻¹).val) hB⟩

set_option maxHeartbeats 500000 in
open Representation in
/-- A single change of frame in the compact blocks identifies every
skew matrix in the signed exchange with its action on the original
compact constituent. The frame correction is independent of the
matrix and of the intertwining map. -/
theorem exists_wallExchange_compactFrame
    {G : Type} [Fintype G] [DecidableEq G] (lab : Fin n → G)
    (e : Fin r ⊕ I ≃ Fin n) (ε : Fin n → Bool) (y : Fin n → ℝ)
    (V : Representations (L y)) (τ : CompactType (compactSymplecticCoordinateAlgebra n))
    (j : WithConv ((B y) →ₐ[ℂ] ℂ) →* matrixBlockPoints lab)
    (Q : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hQ : Q.val ∈ matrixBlockLie lab) (hQ' : (Q⁻¹).val ∈ matrixBlockLie lab)
    (F : Representation.Equiv ((matrixBlockPointRepresentation lab τ.action).comp j)
      ((pointRepresentation τ.action).comp (BialgHom.mapDomain (c y))))
    (hF : ∀ u, F u = atPoint (lemma47NativePointOfMatrix n Q).ofConv τ.action u) :
    ∃ u₀ : matrixBlockPoints lab,
      (Q * matrixBlockPointsEmbedding lab u₀).val =
        Matrix.diagonal (fun j : Fin n ↦ if ε j then Complex.I else 1) ∧
      ∀ (f : Representation.IntertwiningMap ((matrixBlockPointRepresentation lab τ.action).comp j)
        (pointRepresentation V.coaction))
        (Y : Matrix (Fin r) (Fin r) ℂ) (hY : -Y.transpose = Y)
        (hy : signedExchangeSymplecticLieBlock e ε Y ∈ l y) (u : Fin τ.dim → ℂ),
        let g := fun v ↦ f (matrixBlockPointRepresentation lab τ.action u₀ v)
        V.action ⟨signedExchangeSymplecticLieBlock e ε Y, hy⟩ (g u) =
          g (originalCompactMatrixAction n τ.action (exchangeBlockMatrix e Y) u) := by
  obtain ⟨b, hb, hbInv⟩ := exists_wallPhaseBlockPoint lab ε Q hQ hQ'
  let blockPoint := matrixBlockPointsEmbedding lab b
  refine ⟨b, hb, ?_⟩
  intro f Y hY hy u g
  obtain ⟨D,hD,hM⟩ := exists_wallCompactTangent_of_signedExchange e ε y Y hY hy
  let f₀ := f.comp F.symm.toIntertwiningMap
  have hg (u : Fin τ.dim → ℂ) :
      g u = f₀ (atPoint (lemma47NativePointOfMatrix n (Q * blockPoint)).ofConv τ.action u) := by
    change f (matrixBlockPointRepresentation lab τ.action b u) =
      f (F.symm (atPoint (lemma47NativePointOfMatrix n (Q * blockPoint)).ofConv τ.action u))
    apply congrArg (fun a ↦ f a)
    apply F.injective
    change F (matrixBlockPointRepresentation lab τ.action b u) =
      F (F.symm (atPoint (lemma47NativePointOfMatrix n (Q * blockPoint)).ofConv τ.action u))
    rw [F.apply_symm_apply, hF]
    let P := lemma47NativePointOfMatrixHom n
    change (pointRepresentation τ.action) (P Q) ((pointRepresentation τ.action) (P blockPoint) u) =
      (pointRepresentation τ.action) (P (Q * blockPoint)) u
    rw [map_mul P, map_mul, Module.End.mul_apply]
  have hD' : (L y).inclusion D = ⟨signedExchangeSymplecticLieBlock e ε Y, hy⟩ := Subtype.ext hD
  have hM' : originalNativeCompactLieEquiv n
      ((originalCompactTangentEquiv n).symm (coordinateTangentMap (c y) D)) =
      (Q * blockPoint).val * exchangeBlockMatrix e Y * ((Q * blockPoint)⁻¹).val :=
    hM.trans (congrArg₂ (fun T U ↦ T * exchangeBlockMatrix e Y * U) hb.symm hbInv.symm)
  let q' := lemma47NativePointOfMatrix n (Q * blockPoint)
  let action := originalCompactMatrixAction n τ.action (exchangeBlockMatrix e Y)
  calc
    _ = V.action ((L y).inclusion D) (g u) :=
      congrArg (fun a ↦ V.action a (g u)) hD'.symm
    _ = V.action ((L y).inclusion D) (f₀ (atPoint q'.ofConv τ.action u)) :=
      congrArg (fun a ↦ V.action ((L y).inclusion D) a) (hg u)
    _ = f₀ (atPoint q'.ofConv τ.action (action u)) :=
      lemma47WallFramedIntertwiner_differential y V τ.action f₀ D (Q * blockPoint)
        (exchangeBlockMatrix e Y) hM' u
    _ = _ := (hg (action u)).symm

end ClassicalFPP.SectionFour
