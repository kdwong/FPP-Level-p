import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourTrivialPrescribedWallTraces
import ClassicalFPP.SectionFourTrivialActualWallRows
import ClassicalFPP.SectionFourTrivialEndNativeTypes
import ClassicalFPP.SectionFourTrivialEndReflectionNativeProjection

noncomputable section
open Langlands.HarishChandra

set_option quotPrecheck false

open Matrix LieAlgebra LieModule Representation Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option maxRecDepth 3200
set_option pp.sorrySource true
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] lemma47_matrixDiagonal_nilpotent

private local instance (d : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin d) ℝ) := isKilling_sp
private local instance (d : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin d) ℝ) := isKilling_complexification

variable {n m R j b : ℕ}
local notation "r" => n + 1
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "J" => Lemma47SplitBlock R j b
local notation "C" => compactSymplecticCoordinateAlgebra r
local notation "W" μ => originalNativeCompactWeight r (fun i ↦ ((μ i : ℤ) : ℂ))
local notation "Vec" τ => (Fin (τ).dim → ℂ)
local notation "Qt" ξ => (matrixRowWeight r (fun i ↦ ((ξ i : ℤ) : ℂ)) : matrixDiagonalLie r → ℂ)

private local instance (τ : CompactType C) : LieRingModule (Matrix (Fin r) (Fin r) ℂ) (Vec τ) :=
  LieRingModule.compLieHom (Vec τ) (originalCompactMatrixAction r τ.action)
private local instance (τ : CompactType C) : LieModule ℂ (Matrix (Fin r) (Fin r) ℂ) (Vec τ) :=
  LieModule.compLieHom (Vec τ) (originalCompactMatrixAction r τ.action)

private def endConstituentMatrixAction (τ : CompactType C) (M : Matrix (Fin r) (Fin r) ℂ)
    (u : Vec τ) : Vec τ :=
  let α : Matrix (Fin r) (Fin r) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Vec τ) :=
    originalCompactMatrixAction r (V := Vec τ) τ.action
  α M u

private def endConstituentPointAction (τ : CompactType C) (p : (ℂ ⊗[ℝ] C) →ₐ[ℂ] ℂ) :
    Module.End ℂ (Vec τ) :=
  atPoint (V := Vec τ) p τ.action

private def endWallEvaluationEquivariant (τ : CompactType C)
    {E V : Type} [CommRing E] [Bialgebra ℂ E] [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ E V) (res : (ℂ ⊗[ℝ] C) →ₐ[ℂ] E)
    (F : (Vec τ) →ₗ[ℂ] V) : Prop :=
  ∀ (p : E →ₐ[ℂ] ℂ) (u : Vec τ),
    F (endConstituentPointAction (n := n) τ (p.comp res) u) =
      atPoint («B» := E) (V := V) p c (F u)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))
    (d : Lemma47SplitBlock R j b → ℝ)
    (hd : ∀ p, 0 < d p) (he : Function.Injective d)
    (A : ℕ) (hA : 0 < A) (k : Fin R → ℕ) (hk : ∀ j, 0 < k j)
    (H : HC.{0} (splitSymplecticPresentation m).pair) (hH : (ABPTV.inCoordinates (splitSymplecticPresentation m) H).IsIrreducible)
    (u₀ : H.obj.V) (hu₀ : u₀ ≠ 0)
    (hscalar : ∀ M : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) H).coaction M u₀ = ((A : ℂ) * M.trace) • u₀)
    (hlower : ∀ M : symmetricMatrices (Fin m), H.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower M)) u₀ = 0)
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra (n + 1))) (μ ν : Fin (n + 1) → ℤ)
    (e₀ : EnlargedCompactWeight.Coordinates R j b m ≃ Fin (n + 1))
    (hμ : ∀ j, μ j = (EnlargedCompactWeight.original (A : ℤ) k).row (e₀.symm j))
    (hμdom : Antitone μ) (hνdom : Antitone ν) (hcap : ∀ j, ν j ≤ (A : ℤ) + 1)
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
    (hτ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight τ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))))
    (hocc : τ.Occurs (compactPieriTensorCoaction δ (lemma47SymmetricSquare (n + 1))))

local notation "x" => @lemma47SplitAxis (n + 1) (Fin m) (Lemma47SplitBlock R j b) I e d
local notation "B" => ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x
local notation "res" => lemma47SplitCompactComplexRestriction x
local notation "q₀" => lemma47NativePointOfMatrix r (lemma47CompactIsotropicFrame e)
local notation "f" => lemma47ProductBlockLabel (n := n) e
local notation "ord" => lemma47WallOrder e

private def endInducingCoefficient (H₀ : Representations (originalSymplecticCartanPair m).pairCoordinates) :
    Representations (lemma47SplitLeviPair x) :=
  lemma47SplitInducingCoefficient e d hd he A k hk H₀

include hA hH u₀ hu₀ hscalar hlower δ μ ν e₀ hμ hμdom hνdom hcap hδ hτ hocc in
/-- A contributing compact constituent at the prescribed end wall has
the determinant-dual or determinant-defining highest weight, in the
actual ordered end block. -/
theorem prescribedEndWall_contributing_row (q : Fin b) :
    let q₀' : J := .inr (.inr q)
    let L : Option J → Option {j : J // j ≠ q₀'} := ComplementaryRootSignature.endBlockMap q₀'
    let lab : Fin r → Option {j : J // j ≠ q₀'} := L ∘ lemma47ProductBlockLabel (n := n) e
    ∀ (D : Subrepresentation (matrixBlockPointRepresentation lab τ.action)), IsAtom D →
    let Z₀ := endInducingCoefficient e d hd he A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
    ∀ (F : (Vec τ) →ₗ[ℂ] Z₀.V),
      (∃ u : Vec τ, u ∈ D.toSubmodule ∧
        F (endConstituentPointAction (n := n) τ (q₀).ofConv u) ≠ (0 : Z₀.V)) →
      endWallEvaluationEquivariant (n := n) τ (E := B) (V := Z₀.V) Z₀.coaction (res).toAlgHom F →
      ∃ (g : Fin (m + 1) ≃ {i : Fin r // lab i = none}) (ξ : Fin r → ℤ) (u : D.toSubmodule),
        (u : Vec τ) ≠ 0 ∧ (u : Vec τ) ∈ weightSpace (Vec τ) (Qt ξ) ∧
        (∀ i j : Fin r, lab i = lab j → ord i < ord j →
          endConstituentMatrixAction (n := n) τ (Matrix.single i j (1 : ℂ)) (u : Vec τ) = 0) ∧
        StrictMono (fun j ↦ ord (g j).val) ∧
        ((∀ j, ξ (g j).val = if j = Fin.last m then (A : ℤ) - 1 else A) ∨
          ∀ j, ξ (g j).val = if j = 0 then (A : ℤ) + 1 else A) := by
  intro q₀' L lab D hD Z₀ F hF hCov
  have hsize : Fintype.card {i : Fin r // lab i = none} = m + 1 := by
    change Fintype.card {i : Fin r // (lemma47ProductBlockLabel e i).bind (splitEndWallLabels q₀') = none} = m + 1
    rw [lemma47_wall_end_card e q₀']
    simp [q₀']
  obtain ⟨g,ξ,u,ε,hu,hξ,hupper,hε,hord,hrow,_⟩ :=
    lemma47_wall_row_of_contributing_atom e d hd he L none
      (ComplementaryRootSignature.endBlockMap_off_active q₀') (m + 1) hsize A hA k hk
      ((m + 1 : ℕ) * (A : ℤ) - 1)
      (prescribedEndWall_original_trace e q A k)
      H hH u₀ hu₀ hscalar hlower δ τ μ ν e₀ hμ hμdom hνdom hcap hδ hτ hocc D hD F hF hCov
  exact ⟨g,ξ,u,hu,hξ,hupper,hord,(hrow.endWall hε).elim (fun h ↦ .inl h.2) (fun h ↦ .inr h.2)⟩

include hA hH u₀ hu₀ hscalar hlower δ μ ν e₀ hμ hμdom hνdom hcap hδ hτ hocc in
/-- The contributing end constituent is the determinant twist of the
defining or dual defining module, tensored with its other factors.
The identification uses the ordered axes of the original row. -/
theorem prescribedEndWall_contributing_tensor (q : Fin b) :
    let q₀' : J := .inr (.inr q)
    let L : Option J → Option {j : J // j ≠ q₀'} := ComplementaryRootSignature.endBlockMap q₀'
    let lab : Fin r → Option {j : J // j ≠ q₀'} := L ∘ lemma47ProductBlockLabel (n := n) e
    let G := Matrix.GeneralLinearGroup {i : Fin r // lab i = none} ℂ
    let K := ∀ j : {a : Option {i : J // i ≠ q₀'} // a ≠ none},
      Matrix.GeneralLinearGroup {i : Fin r // lab i = j.val} ℂ
    let π : matrixBlockPoints lab →* G × K := (matrixBlockPoints_activeEquiv lab none).toMonoidHom
    ∀ (D : Subrepresentation (matrixBlockPointRepresentation lab τ.action)), IsAtom D →
    let Z₀ := endInducingCoefficient e d hd he A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
    ∀ (F : (Vec τ) →ₗ[ℂ] Z₀.V),
      (∃ u : Vec τ, u ∈ D.toSubmodule ∧
        F (endConstituentPointAction (n := n) τ (q₀).ofConv u) ≠ (0 : Z₀.V)) →
      endWallEvaluationEquivariant (n := n) τ (E := B) (V := Z₀.V) Z₀.coaction (res).toAlgHom F →
      ∃ (g : Fin (m + 1) ≃ {i : Fin r // lab i = none})
        (raised : Bool) (σ : FDRep ℂ K),
        StrictMono (fun j ↦ ord (g j).val) ∧
        let Q := (lemma47NativePointOfMatrixHom (m + 1)).comp
          (Units.map (Matrix.reindexAlgEquiv ℂ ℂ g.symm).toMonoidHom)
        Nonempty ((Representation.tprod
          (((pointRepresentation (endNativeCompactType A raised)).comp Q).comp
            ((MonoidHom.fst G K).comp π))
          (σ.ρ.comp ((MonoidHom.snd G K).comp π))).Equiv D.toRepresentation) := by
  intro q₀' L lab G K π D hD Z₀ F hF hCov
  obtain ⟨g,ξ,u,hu,hξ,hE,hg,hrow⟩ := prescribedEndWall_contributing_row e d hd he A hA k hk H hH
    u₀ hu₀ hscalar hlower δ τ μ ν e₀ hμ hμdom hνdom hcap hδ hτ hocc q D hD F hF hCov
  obtain ⟨raised,hr⟩ : ∃ raised : Bool, ∀ j : Fin (m + 1), (ξ (g j).val : ℂ) =
      (A : ℂ) + (if raised then (if j = 0 then 1 else 0) else (if j = Fin.last m then -1 else 0)) := by
    rcases hrow with h | h
    · refine ⟨false,fun j ↦ ?_⟩
      rw [h j]
      by_cases hj : j = Fin.last m <;> simp [hj, sub_eq_add_neg]
    · refine ⟨true,fun j ↦ ?_⟩
      rw [h j]
      by_cases hj : j = 0 <;> simp [hj, Int.cast_add]
  let b := blockAxesOfEquiv (L ∘ f) none g.symm
  let ι (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) := Matrix.reindex b b
    (Matrix.fromBlocks X 0 0 (0 : Matrix {i : Fin r // (L ∘ f) i ≠ none}
      {i : Fin r // (L ∘ f) i ≠ none} ℂ))
  have hb (i : Fin (m + 1)) : b (.inl i) = (g i).val := by
    change (g.symm.symm i).val = _
    rfl
  have hunit (i j : Fin (m + 1)) : ι (Matrix.single i j 1) =
      Matrix.single (g i).val (g j).val (1 : ℂ) := by
    rw [← hb i, ← hb j]
    ext a b'
    obtain ⟨s,rfl⟩ := b.surjective a
    obtain ⟨t,rfl⟩ := b.surjective b'
    rcases s with s | s <;> rcases t with t | t <;>
      simp [ι, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.single_apply, b.injective.eq_iff]
  have hdiag (X : matrixDiagonalLie (m + 1)) :
      ι X.val = Matrix.diagonal
        (fun s ↦ (b.symm s).elim (fun i ↦ X.val i i) (fun _ ↦ 0)) := by
    ext a b'
    obtain ⟨s,rfl⟩ := b.surjective a
    obtain ⟨t,rfl⟩ := b.surjective b'
    simp only [ι, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply,
      b.injective.eq_iff, Equiv.symm_apply_apply]
    rcases s with s | s <;> rcases t with t | t
    · rw [Matrix.fromBlocks_apply₁₁]
      by_cases hst : s = t
      · subst t
        simp
      · have hzero : X.val s t = 0 := X.property hst
        simp [hst, hzero]
    · simp
    · simp
    · simp
  let α := endConstituentMatrixAction (n := n) τ
  obtain ⟨σ,hσ⟩ := endNativeTensor_of_highest (L ∘ f) none g.symm τ.action D hD A raised u hu
    (fun X ↦ by
      change α (ι X.val) (u : Vec τ) = _
      rw [hdiag]
      let a : Fin (n + 1) → ℂ :=
        fun s ↦ (b.symm s).elim (fun i ↦ X.val i i) (fun _ ↦ 0)
      let Y : matrixDiagonalLie (n + 1) := matrixDiagonalParameter (n + 1) a
      have hY := (mem_weightSpace _ _).mp hξ Y
      rw [(matrixDiagonalLie (n + 1)).coe_bracket_of_module] at hY
      have hweight : (Qt ξ) Y = ∑ s, (ξ s : ℂ) * a s := by
        change (∑ s, (ξ s : ℂ) * (Matrix.diagonal a) s s) = _
        simp only [Matrix.diagonal_apply_eq]
      have he : α (Matrix.diagonal a) (u : Vec τ) =
          (∑ s, (ξ s : ℂ) * a s) • (u : Vec τ) :=
        hY.trans (congrArg (fun c : ℂ ↦ c • (u : Vec τ)) hweight)
      rw [he]
      congr 1
      rw [← b.sum_comp, Fintype.sum_sum_type]
      simp only [a, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      rw [hb, hr] <;> rfl)
    (fun i j hij ↦ by
      change α (ι (Matrix.single i j 1)) (u : Vec τ) = 0
      rw [hunit]
      exact hE _ _ ((g i).property.trans (g j).property.symm) (hg hij))
  exact ⟨g,raised,σ,hg,hσ⟩

include hA hH u₀ hu₀ hscalar hlower δ μ ν e₀ hμ hμdom hνdom hcap hδ hτ hocc in
/-- In the prescribed end frame the moving line is the last axis,
independently of the ordering used to read the highest row. -/
theorem prescribedEndWall_contributing_tensor_fixedFrame (q : Fin b) :
    let q₀' : J := .inr (.inr q)
    let L : Option J → Option {j : J // j ≠ q₀'} := ComplementaryRootSignature.endBlockMap q₀'
    let lab : Fin r → Option {j : J // j ≠ q₀'} := L ∘ lemma47ProductBlockLabel (n := n) e
    let G := Matrix.GeneralLinearGroup {i : Fin r // lab i = none} ℂ
    let K := ∀ j : {a : Option {i : J // i ≠ q₀'} // a ≠ none},
      Matrix.GeneralLinearGroup {i : Fin r // lab i = j.val} ℂ
    let π : matrixBlockPoints lab →* G × K := (matrixBlockPoints_activeEquiv lab none).toMonoidHom
    let E := prescribedEndActiveEquiv e q
    ∀ (D : Subrepresentation (matrixBlockPointRepresentation lab τ.action)), IsAtom D →
    let Z₀ := endInducingCoefficient e d hd he A k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
    ∀ (F : (Vec τ) →ₗ[ℂ] Z₀.V),
      (∃ u : Vec τ, u ∈ D.toSubmodule ∧
        F (endConstituentPointAction (n := n) τ (q₀).ofConv u) ≠ (0 : Z₀.V)) →
      endWallEvaluationEquivariant (n := n) τ (E := B) (V := Z₀.V) Z₀.coaction (res).toAlgHom F →
      ∃ (raised : Bool) (σ : FDRep ℂ K),
        let Q := (lemma47NativePointOfMatrixHom (m + 1)).comp
          (Units.map (Matrix.reindexAlgEquiv ℂ ℂ E.symm).toMonoidHom)
        Nonempty ((Representation.tprod
          (((pointRepresentation (endNativeCompactType A raised)).comp Q).comp
            ((MonoidHom.fst G K).comp π))
          (σ.ρ.comp ((MonoidHom.snd G K).comp π))).Equiv D.toRepresentation) := by
  intro q₀' L lab G K π E D hD Z₀ F hF hCov
  obtain ⟨g,raised,ω,_,⟨H.obj.V⟩⟩ := prescribedEndWall_contributing_tensor e d hd he A hA k hk H hH
    u₀ hu₀ hscalar hlower δ τ μ ν e₀ hμ hμdom hνdom hcap hδ hτ hocc q D hD F hF hCov
  let Q (frame : Fin (m + 1) ≃ {i : Fin r // lab i = none}) :=
    (lemma47NativePointOfMatrixHom (m + 1)).comp
      (Units.map (Matrix.reindexAlgEquiv ℂ ℂ frame.symm).toMonoidHom)
  let σ (frame : Fin (m + 1) ≃ {i : Fin (n + 1) // lab i = none}) :=
    (pointRepresentation (endNativeCompactType A raised)).comp (Q frame)
  let R (frame : Fin (m + 1) ≃ {i : Fin (n + 1) // lab i = none}) :=
    Representation.tprod ((σ frame).comp ((MonoidHom.fst G K).comp π))
    (ω.ρ.comp ((MonoidHom.snd G K).comp π))
  let M := E.trans g.symm
  let T : (Fin (m + 1) → ℂ) ≃ₗ[ℂ] (Fin (m + 1) → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ M.symm
  let F₀ : (R E).Equiv (R g) :=
    Representation.Equiv.mk (TensorProduct.congr T (LinearEquiv.refl ℂ ω)) (fun element ↦ by
      apply TensorProduct.ext'
      intro v w
      let z := (π element).1
      change T (σ E z v) ⊗ₜ[ℂ] ω.ρ (π element).2 w = σ g z (T v) ⊗ₜ[ℂ] ω.ρ (π element).2 w
      congr 1
      let p := Units.map (Matrix.reindexAlgEquiv ℂ ℂ E.symm).toMonoidHom z
      have hp : Units.map (Matrix.reindexAlgEquiv ℂ ℂ M).toMonoidHom p =
          Units.map (Matrix.reindexAlgEquiv ℂ ℂ g.symm).toMonoidHom z := by
        apply Units.ext
        ext i j
        change z.val (E (M.symm i)) (E (M.symm j)) = z.val (g i) (g j)
        change z.val (E (E.symm (g i))) (E (E.symm (g j))) = z.val (g i) (g j)
        exact congrArg₂ z.val (E.apply_symm_apply (g i)) (E.apply_symm_apply (g j))
      have h := endNativeCompactType_reindex A raised M p v
      change _ = _ at h
      rw [hp] at h
      exact h.symm)
  exact ⟨raised,ω,⟨F₀.trans H.obj.V⟩⟩

end ClassicalFPP.SectionFour
