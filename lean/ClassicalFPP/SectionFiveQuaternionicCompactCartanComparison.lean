import ClassicalFPP.SectionFiveQuaternionicFullCartanCompact
import ClassicalFPP.SectionFiveQuaternionicCompactCartan
import ClassicalFPP.SectionFiveQuaternionicRootSpaceTransport

/-! Comparison of the full quaternionic Cartan with the original compact Cartan. -/

noncomputable section

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

private theorem isDiag_reindex_iff {A B : Type*} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (X : Matrix A A ℂ) :
    (Matrix.reindex e e X).IsDiag ↔ X.IsDiag := by
  constructor
  · intro h
    have hs := h.submatrix e.injective
    change ((X.submatrix e.symm e.symm).submatrix e e).IsDiag at hs
    simpa using hs
  · intro h
    change (X.submatrix e.symm e.symm).IsDiag
    exact h.submatrix e.symm.injective

variable (p q : ℕ)
local notation "E" => quaternionicCompactBlockCoordinates (Fin p) (Fin q)
local notation "spP" => LieAlgebra.Symplectic.sp (Fin p) ℂ
local notation "spQ" => LieAlgebra.Symplectic.sp (Fin q) ℂ

theorem quaternionicCompactBlockLieHom_isDiag_iff (Z : spP × spQ) :
    ((quaternionicCompactBlockLieHom (Fin p) (Fin q) Z).val).IsDiag ↔
      Z.1.val.IsDiag ∧ Z.2.val.IsDiag := by
  let e := Equiv.sumSumSumComm (Fin p) (Fin q) (Fin p) (Fin q)
  have he := (isDiag_reindex_iff e
    ((E).symm (Matrix.fromBlocks Z.1.val 0 0 Z.2.val))).symm
  change ((E).symm (Matrix.fromBlocks Z.1.val 0 0 Z.2.val)).IsDiag ↔
    ((E) ((E).symm (Matrix.fromBlocks Z.1.val 0 0 Z.2.val))).IsDiag at he
  rw [AlgEquiv.apply_symm_apply] at he
  exact he.trans (by simp [Matrix.isDiag_fromBlocks_iff])

local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "Efull" => quaternionicSymplecticComplexification ε hε
local notation "P" => originalQuaternionicSymplecticCartanPair p q

private local instance : IsKilling ℝ g₀ :=
  quaternionicSymplecticRealLie_isKilling ε hε

private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) :=
  isKilling_complexification

theorem originalQuaternionicCompactLieEquiv_matrix (Z : (P).k) :
    (Efull) (Z : ℂ ⊗[ℝ] g₀) =
      quaternionicCompactBlockLieHom (Fin p) (Fin q)
        (originalQuaternionicCompactLieEquiv p q Z) := by
  let D := (compactTangentEquiv P).symm Z
  have hZ : Z = compactTangentEquiv P D :=
    ((compactTangentEquiv P).apply_symm_apply Z).symm
  rw [hZ]
  have hleft : ((compactTangentEquiv P D : (P).k) : ℂ ⊗[ℝ] g₀) =
      quaternionicCompactOriginalTangentInclusion p q D := rfl
  have hright : originalQuaternionicCompactLieEquiv p q (compactTangentEquiv P D) =
      quaternionicCompactProductDefiningLieEquiv p q D := by
    change quaternionicCompactProductDefiningLieEquiv p q
      ((compactTangentEquiv P).symm (compactTangentEquiv P D)) = _
    rw [LieEquiv.symm_apply_apply]
  rw [hleft, hright]
  change (Efull) (quaternionicCompactOriginalTangentInclusion p q D) =
    quaternionicCompactBlockLieHom (Fin p) (Fin q)
      (quaternionicCompactProductDefiningLieEquiv p q D)
  exact (Efull).apply_symm_apply _

/-- The chosen compact Cartan is precisely the full diagonal Cartan,
regarded inside the original complexified compact Lie algebra. -/
theorem originalQuaternionicCompactCartan_eq_fullComap :
    originalQuaternionicCompactCartan p q =
      (quaternionicFullCartan ε hε).comap (P).k.incl := by
  ext Z
  change ((originalQuaternionicCompactLieEquiv p q Z).1 ∈
      minusculeCartan (I := Fin p) ∧
      (originalQuaternionicCompactLieEquiv p q Z).2 ∈
        minusculeCartan (I := Fin q)) ↔
    (Efull) (Z : ℂ ⊗[ℝ] g₀) ∈ minusculeCartan (I := Fin p ⊕ Fin q)
  simp only [minusculeCartan_mem_iff]
  rw [originalQuaternionicCompactLieEquiv_matrix p q Z]
  exact (quaternionicCompactBlockLieHom_isDiag_iff p q
    (originalQuaternionicCompactLieEquiv p q Z)).symm

theorem originalQuaternionicCompactCartan_map_eq_full :
    (originalQuaternionicCompactCartan p q).map (P).k.incl =
      quaternionicFullCartan ε hε := by
  ext X
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    have hz : Z ∈ (quaternionicFullCartan ε hε).comap (P).k.incl := by
      rw [← originalQuaternionicCompactCartan_eq_fullComap p q]
      exact hZ
    exact hz
  · intro hX
    refine ⟨⟨X, quaternionicFullCartan_le_compact p q hX⟩, ?_, rfl⟩
    rw [originalQuaternionicCompactCartan_eq_fullComap p q]
    exact hX

def originalQuaternionicCompactToFullCartan :
    originalQuaternionicCompactCartan p q →ₗ⁅ℂ⁆ quaternionicFullCartan ε hε where
  toFun T := ⟨((T.val : (P).k) : ℂ ⊗[ℝ] g₀), by
    have hT : T.val ∈ (quaternionicFullCartan ε hε).comap (P).k.incl := by
      rw [← originalQuaternionicCompactCartan_eq_fullComap p q]
      exact T.property
    exact hT⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  map_lie' := Subtype.ext rfl

private theorem originalQuaternionicCompactToFullCartan_bijective :
    Function.Bijective (originalQuaternionicCompactToFullCartan p q) := by
  constructor
  · intro T U he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun H : quaternionicFullCartan ε hε ↦ H.val) he
  · intro H
    have hm : H.val ∈ (originalQuaternionicCompactCartan p q).map (P).k.incl :=
      (originalQuaternionicCompactCartan_map_eq_full p q).symm ▸ H.property
    obtain ⟨T, hT, he⟩ := hm
    exact ⟨⟨T, hT⟩, Subtype.ext he⟩

/-- The actual compact and full quaternionic Cartans are identified by
their inclusions in the original complexified Lie algebra. -/
def originalQuaternionicCartanEquiv :
    originalQuaternionicCompactCartan p q ≃ₗ⁅ℂ⁆ quaternionicFullCartan ε hε :=
  LieEquiv.ofBijective (originalQuaternionicCompactToFullCartan p q)
    (originalQuaternionicCompactToFullCartan_bijective p q)

theorem originalQuaternionicCartanEquiv_include
    (T : originalQuaternionicCompactCartan p q) :
    (originalQuaternionicCartanEquiv p q T).val = ((T.val : (P).k) : ℂ ⊗[ℝ] g₀) := rfl

theorem originalQuaternionicCartanEquiv_project
    (H : quaternionicFullCartan ε hε) :
    ((((originalQuaternionicCartanEquiv p q).symm H).val : (P).k) : ℂ ⊗[ℝ] g₀) = H.val :=
  congrArg Subtype.val ((originalQuaternionicCartanEquiv p q).apply_symm_apply H)

theorem originalQuaternionicCartanEquiv_coordinates
    (T : originalQuaternionicCompactCartan p q) :
    minusculeCartanEquiv (I := Fin p ⊕ Fin q)
      (quaternionicFullCartanEquiv ε hε (originalQuaternionicCartanEquiv p q T)) =
        Sum.elim (originalQuaternionicCompactCartanCoordinates p q T).1
          (originalQuaternionicCompactCartanCoordinates p q T).2 := by
  funext i
  cases i with
  | inl i =>
    change ((Efull) ((T.val : (P).k) : ℂ ⊗[ℝ] g₀)).val (.inl (.inl i)) (.inl (.inl i)) =
      ((originalQuaternionicCompactLieEquiv p q T.val).1).val (.inl i) (.inl i)
    rw [originalQuaternionicCompactLieEquiv_matrix p q T.val]
    simp [quaternionicCompactBlockLieHom, quaternionicCompactBlockCoordinates,
      Matrix.fromBlocks]
  | inr i =>
    change ((Efull) ((T.val : (P).k) : ℂ ⊗[ℝ] g₀)).val (.inl (.inr i)) (.inl (.inr i)) =
      ((originalQuaternionicCompactLieEquiv p q T.val).2).val (.inl i) (.inl i)
    rw [originalQuaternionicCompactLieEquiv_matrix p q T.val]
    simp [quaternionicCompactBlockLieHom, quaternionicCompactBlockCoordinates,
      Matrix.fromBlocks]

def originalQuaternionicCompactContentParameter (α : Weight p) (β : Weight q) :
    originalQuaternionicCompactCartan p q :=
  (originalQuaternionicCartanEquiv p q).symm
    (quaternionicFullCartanParameter ε hε (quaternionicContentCoordinates α β))

theorem originalQuaternionicCompactContentParameter_include
    (α : Weight p) (β : Weight q) :
    (((originalQuaternionicCompactContentParameter p q α β).val : (P).k) :
      ℂ ⊗[ℝ] g₀) = quaternionicContentGrading α β :=
  originalQuaternionicCartanEquiv_project p q _

theorem originalQuaternionicCompactContentParameter_coordinates
    (α : Weight p) (β : Weight q) :
    originalQuaternionicCompactCartanCoordinates p q
      (originalQuaternionicCompactContentParameter p q α β) =
        (fun i : Fin p ↦ (quaternionicContentCoordinates α β (.inl i) : ℂ),
          fun i : Fin q ↦ (quaternionicContentCoordinates α β (.inr i) : ℂ)) := by
  have hc := originalQuaternionicCartanEquiv_coordinates p q
    (originalQuaternionicCompactContentParameter p q α β)
  have he : originalQuaternionicCartanEquiv p q
      (originalQuaternionicCompactContentParameter p q α β) =
      quaternionicFullCartanParameter ε hε (quaternionicContentCoordinates α β) :=
    (originalQuaternionicCartanEquiv p q).apply_symm_apply _
  have hmap : minusculeCartanEquiv (I := Fin p ⊕ Fin q)
      (quaternionicFullCartanEquiv ε hε
        (originalQuaternionicCartanEquiv p q
          (originalQuaternionicCompactContentParameter p q α β))) =
      minusculeCartanEquiv (I := Fin p ⊕ Fin q)
        (symplecticDiagonalParameter (quaternionicContentCoordinates α β)) :=
    (congrArg (fun H : quaternionicFullCartan ε hε ↦
      minusculeCartanEquiv (quaternionicFullCartanEquiv ε hε H)) he).trans
      (congrArg minusculeCartanEquiv
        (quaternionicFullCartanEquiv_parameter ε hε _))
  have hc' := hmap.symm.trans hc
  apply Prod.ext
  · funext i
    have hi := congrFun hc' (.inl i)
    simpa [symplecticDiagonalParameter, minusculeCartanEquiv,
      minusculeCartanCoordinates, SectionFour.symplecticLevi,
      SectionFour.symplecticLeviMatrix, Matrix.fromBlocks] using hi.symm
  · funext i
    have hi := congrFun hc' (.inr i)
    simpa [symplecticDiagonalParameter, minusculeCartanEquiv,
      minusculeCartanCoordinates, SectionFour.symplecticLevi,
      SectionFour.symplecticLeviMatrix, Matrix.fromBlocks] using hi.symm

theorem symplecticDiagonalParameter_coordinates {I : Type*}
    [Fintype I] [DecidableEq I] (a : I → ℝ) :
    minusculeCartanEquiv (symplecticDiagonalParameter a) = fun i ↦ (a i : ℂ) := by
  funext i
  simp [symplecticDiagonalParameter, minusculeCartanEquiv,
    minusculeCartanCoordinates, SectionFour.symplecticLevi,
    SectionFour.symplecticLeviMatrix, Matrix.fromBlocks]

theorem originalQuaternionicCompactContentParameter_factors
    (α : Weight p) (β : Weight q) :
    originalQuaternionicCompactCartanEquiv p q
      (originalQuaternionicCompactContentParameter p q α β) =
        (symplecticDiagonalParameter
          (fun i : Fin p ↦ quaternionicContentCoordinates α β (.inl i)),
         symplecticDiagonalParameter
          (fun i : Fin q ↦ quaternionicContentCoordinates α β (.inr i))) := by
  apply Prod.ext
  · apply (minusculeCartanEquiv (I := Fin p)).injective
    have hc := congrArg Prod.fst
      (originalQuaternionicCompactContentParameter_coordinates p q α β)
    change minusculeCartanEquiv
      (originalQuaternionicCompactCartanEquiv p q
        (originalQuaternionicCompactContentParameter p q α β)).1 = _ at hc
    rw [symplecticDiagonalParameter_coordinates]
    exact hc
  · apply (minusculeCartanEquiv (I := Fin q)).injective
    have hc := congrArg Prod.snd
      (originalQuaternionicCompactContentParameter_coordinates p q α β)
    change minusculeCartanEquiv
      (originalQuaternionicCompactCartanEquiv p q
        (originalQuaternionicCompactContentParameter p q α β)).2 = _ at hc
    rw [symplecticDiagonalParameter_coordinates]
    exact hc

end ClassicalFPP.SectionFive
