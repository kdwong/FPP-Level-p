import ClassicalFPP.SectionFourTrivialTwoLineRankOneImage
import ClassicalFPP.SectionFourTrivialActualWallRows
import ClassicalFPP.SectionFourTrivialWallRotationAcrossAxes
import ClassicalFPP.SectionFourCompactMatrixCovariance
import ClassicalFPP.SectionFourTrivialLocalWeights
import ClassicalFPP.DiagonalWeightSubmodule
import ClassicalFPP.SectionFourTrivialAlgebraicRankOne
import ClassicalFPP.SectionFourTrivialRelativeWallEvaluation
import ClassicalFPP.SectionFourTrivialTwoLineEvaluationTransfer
import ClassicalFPP.SectionFourTrivialActualTwoLineLocalDifferential

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra LieModule Representation WithConv CategoryTheory
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] lemma47_matrixDiagonal_nilpotent

variable {r : ℕ} {G : Type} [Fintype G] [DecidableEq G]
local notation "I" => Fin (r + 1)
local notation "C" => compactSymplecticCoordinateAlgebra (r + 1)
local notation "Vec" τ => (Fin (τ).dim → ℂ)
local notation "D" => matrixDiagonalLie (r + 1)
local notation "weight" β => (matrixRowWeight (r + 1) (fun i ↦ (β i : ℂ)) : D → ℂ)

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (τ : CompactType C) : LieRingModule (Matrix I I ℂ) (Vec τ) :=
  LieRingModule.compLieHom (Vec τ) (originalCompactMatrixAction (r + 1) τ.action)
private local instance (τ : CompactType C) : LieModule ℂ (Matrix I I ℂ) (Vec τ) :=
  LieModule.compLieHom (Vec τ) (originalCompactMatrixAction (r + 1) τ.action)

open RealPlane in
/-- On a contributing compact summand, the actual two-line recurrence
separates its inducing evaluation, for either signed orientation of the
wall. -/
theorem twoLineWall_nonzero_on_compact_summand
    (y : I → ℝ) (τ : CompactType C) (label : I → G)
    (U : Subrepresentation (matrixBlockPointRepresentation label τ.action))
    (V W : Representations (lemma47SplitLeviPair y))
    {E : Type} [AddCommGroup E] [Module ℂ E]
    (ev : V.V →ₗ[ℂ] E) (ev' : W.V →ₗ[ℂ] E)
    (j : WithConv ((ℂ ⊗[ℝ] lemma47SplitCompactCoordinate y) →ₐ[ℂ] ℂ) →* matrixBlockPoints label)
    (Q : Matrix.GeneralLinearGroup I ℂ)
    (hQ : Q.val ∈ matrixBlockLie label) (hQ' : (Q⁻¹).val ∈ matrixBlockLie label)
    (F : Representation.Equiv ((matrixBlockPointRepresentation label τ.action).comp j)
      ((pointRepresentation τ.action).comp (BialgHom.mapDomain (lemma47SplitCompactComplexRestriction y))))
    (hF : ∀ u, F u = atPoint (lemma47NativePointOfMatrix (r + 1) Q).ofConv τ.action u)
    (f : Representation.IntertwiningMap ((matrixBlockPointRepresentation label τ.action).comp j)
      (pointRepresentation V.coaction))
    {K : Type} [Fintype K] [DecidableEq K] (e : Fin 2 ⊕ K ≃ I) (s : I → Bool)
    (hc : let w := OrdinaryInduction.splitDiagonalWeights (R := ℝ) y
      let σ := exchangeSignedAxes s
      w (σ (.inl (e (.inl 0)))) = w (σ (.inl (e (.inl 1)))))
    (p : ℤ) (hp : p = 0 ∨ p = 1)
    (hweights : let a := e (.inl 0)
      let b := e (.inl 1)
      let M := Complex.I • (Matrix.single b a (1 : ℂ) - Matrix.single a b 1)
      U.toSubmodule ≤ ⨆ q : {q : ℤ // q ∈ (if p = 0 then ({-2, 0, 2} : Set ℤ) else {-1, 1})},
        U.toSubmodule ⊓ (originalCompactMatrixAction (r + 1) τ.action M).eigenspace (q.val : ℂ))
    (A : V ⟶ W) (u : ℂ) (hu : u ≠ 0) (hu₁ : u ≠ 1)
    (hpar : ∀ Y : planeLie, Y.val 1 0 = 0 →
      ev.comp ((V.action.comp (lemma47TwoLineWallLie e s y hc)) Y) = ((u + 1) * Y.val 0 0) • ev)
    (hnorm : ∀ v, V.action (lemma47TwoLineWallLie e s y hc planeH) v = (p : ℂ) • v →
      ev' (Representations.linearMap A v) = ev v)
    (hdetect : ∃ w ∈ U.toSubmodule, ev (f w) ≠ 0) :
    ∃ w ∈ U.toSubmodule, Representations.linearMap A (f w) ≠ 0 := by
  let J := lemma47TwoLineWallLie e s y hc
  let a := e (.inl 0)
  let b := e (.inl 1)
  let M := Complex.I • (Matrix.single b a (1 : ℂ) - Matrix.single a b 1)
  obtain ⟨D₀, hJ⟩ := exists_lemma47TwoLineWall_compactCartan e s y hc
  let z := Matrix.diagonal (fun i : I ↦ if s i then Complex.I else 1)
  let z' := Matrix.diagonal (fun i : I ↦ if s i then -Complex.I else 1)
  have hz : z * z' = 1 := by
    change Matrix.diagonal _ * Matrix.diagonal _ = _
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      cases he : s i <;> simp [he, Complex.I_sq]
    · simp [h]
  let Z : Matrix.GeneralLinearGroup I ℂ := ⟨z, z', hz, mul_eq_one_comm.mp hz⟩
  have hZ : (Z.val : Matrix I I ℂ) ∈ matrixBlockLie label := by
    intro i j h
    exact Matrix.diagonal_apply_ne _ (fun e ↦ h (congrArg label e))
  have hZ' : ((Z⁻¹).val : Matrix I I ℂ) ∈ matrixBlockLie label := by
    intro i j h
    exact Matrix.diagonal_apply_ne _ (fun e ↦ h (congrArg label e))
  obtain ⟨Q₀, hQ₀⟩ := matrixBlockPointsEmbedding_of_supported label Q hQ hQ'
  obtain ⟨Z₀, hZ₀⟩ := matrixBlockPointsEmbedding_of_supported label Z hZ hZ'
  let B₀ := Q₀⁻¹ * Z₀
  let ρ := matrixBlockPointRepresentation label τ.action
  let B := matrixBlockPointsEmbedding label B₀
  have hB : Q * B = Z := by
    change Q * matrixBlockPointsEmbedding label (Q₀⁻¹ * Z₀) = Z
    rw [map_mul, map_inv, hQ₀, hZ₀, ← mul_assoc, mul_inv_cancel, one_mul]
  have hM : originalNativeCompactLieEquiv (r + 1)
        ((originalCompactTangentEquiv (r + 1)).symm
          (coordinateTangentMap (lemma47SplitCompactComplexRestriction y) D₀)) =
        (Q * B).val * M * ((Q * B)⁻¹).val := by
    have hphase := lemma47TwoLineWall_compactCartan_matrix e s y hc D₀ hJ
    have hMatrix := congrArg (fun T : Matrix.GeneralLinearGroup I ℂ ↦ T.val) hB
    have hInverse := congrArg (fun T : Matrix.GeneralLinearGroup I ℂ ↦ (T⁻¹).val) hB
    exact hphase.trans (congrArg₂ (fun X Y ↦ X * M * Y) hMatrix.symm hInverse.symm)
  let f₀ := f.comp F.symm.toIntertwiningMap
  let g := f.toLinearMap.comp (ρ B₀)
  have hg (v : Vec τ) : g v = f₀
      (atPoint (lemma47NativePointOfMatrix (r + 1) (Q * B)).ofConv τ.action v) := by
    change f (ρ B₀ v) = f (F.symm
      (atPoint (lemma47NativePointOfMatrix (r + 1) (Q * B)).ofConv τ.action v))
    apply congrArg (fun w ↦ f w)
    apply F.injective
    change F (ρ B₀ v) =
      F (F.symm (atPoint (lemma47NativePointOfMatrix (r + 1) (Q * B)).ofConv τ.action v))
    rw [F.apply_symm_apply, hF]
    change (pointRepresentation τ.action) (lemma47NativePointOfMatrix (r + 1) Q)
      ((pointRepresentation τ.action) (lemma47NativePointOfMatrix (r + 1) B) v) =
      (pointRepresentation τ.action) (lemma47NativePointOfMatrix (r + 1) (Q * B)) v
    let N := lemma47NativePointOfMatrixHom (r + 1)
    change (pointRepresentation τ.action) (N Q) ((pointRepresentation τ.action) (N B) v) =
      (pointRepresentation τ.action) (N (Q * B)) v
    rw [map_mul N, map_mul, Module.End.mul_apply]
  have hCartan : (V.action (J planeH)).comp g =
      g.comp (originalCompactMatrixAction (r + 1) τ.action M) := by
    apply LinearMap.ext
    intro v
    change V.action (J planeH) (g v) = g (originalCompactMatrixAction (r + 1) τ.action M v)
    have hd := lemma47WallFramedIntertwiner_differential y V τ.action f₀ D₀ (Q * B) M hM v
    exact (congrArg₂ (fun Z w ↦ V.action Z w) hJ.symm (hg v)).trans
      (hd.trans (hg (originalCompactMatrixAction (r + 1) τ.action M v)).symm)
  by_contra hzero
  have hz (v : Vec τ) (hv : v ∈ U.toSubmodule) :
      Representations.linearMap A (g v) = 0 := by
    by_contra hv'
    exact hzero ⟨ρ B₀ v, U.apply_mem_toSubmodule B₀ hv, hv'⟩
  have hker := twoLine_wall_detected_constituent
    (V.action.comp J) (W.action.comp J) ev ev' u p hp hu hu₁ hpar
    (Representations.linearMap A) (fun Y v ↦ (Representations.morphism_intertwines A).1 (J Y) v)
    hnorm (originalCompactMatrixAction (r + 1) τ.action M) U.toSubmodule g hCartan hz hweights
  obtain ⟨v, hv, hne⟩ := hdetect
  have h := hker (U.apply_mem_toSubmodule B₀⁻¹ hv)
  change ev (f (ρ B₀ (ρ B₀⁻¹ v))) = 0 at h
  rw [Representation.self_inv_apply] at h
  exact hne h

end ClassicalFPP.SectionFour
