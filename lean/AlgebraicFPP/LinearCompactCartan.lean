import SharedGK.Modules.Basic
import AlgebraicFPP.TypeACartan
import ClassicalFPP.SectionSixMatrixWeights

noncomputable section
open LieAlgebra LieModule Matrix Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [Fintype I] [DecidableEq I]
  (P : CartanPair A g)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g

namespace MatrixRealization
variable (M : MatrixRealization (ℂ ⊗[ℝ] g) I)


/-- The part of the diagonal Cartan contained in the compact algebra. -/
def compactDiagonal : LieSubalgebra ℂ P.k := M.h.comap P.k.incl

theorem compact_cartan (T : M.compactDiagonal P)
    (ht : Function.Injective fun i ↦ (M.φ T.val.val i i).re) :
    (M.compactDiagonal P).IsCartanSubalgebra where
  nilpotent := by
    letI : IsLieAbelian (M.compactDiagonal P) :=
      ⟨fun X Y ↦ Subtype.ext (Subtype.ext (M.commute X.property Y.property))⟩
    infer_instance
  self_normalizing := by
    let H := M.compactDiagonal P
    apply le_antisymm _ H.le_normalizer
    intro x hx i j hij
    have h₁ : ⁅T.val.val,x.val⁆ ∈ M.diagonal :=
      (H.mem_normalizer_iff' x).mp hx T.val T.property
    have he := h₁ i j hij
    rw [M.bracket_entry (T := T.val.val) T.property] at he
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr
      (fun e ↦ hij (ht (congrArg Complex.re e))))

def compactEntry (i : I) : Module.Dual ℂ (M.compactDiagonal P) where
  toFun X := M.φ X.val.val i i
  map_add' X Y := by change M.φ (X.val.val + Y.val.val) i i = _; rw [map_add,Matrix.add_apply]
  map_smul' z X := by change M.φ (z • X.val.val) i i = _; rw [map_smul,Matrix.smul_apply]; rfl

theorem compact_regular [(M.compactDiagonal P).IsCartanSubalgebra]
    (T : M.compactDiagonal P) (ht : Function.Injective fun i ↦ (M.φ T.val.val i i).re)
    (a : (M.compactDiagonal P).root) : (a.val T).re ≠ 0 := by
  let F := M.φ.comp P.k.incl
  have hf : Function.Injective F := fun _ _ e ↦ Subtype.ext (M.injective e)
  obtain ⟨x,_,i,j,_,he⟩ := SectionSix.exists_matrix_weight_entry F.toLinearMap hf
    (M.compactEntry P) (fun U Y k l ↦ M.bracket_entry U.property Y.val k l) a.val
  intro hz
  rw [he,Complex.sub_re,sub_eq_zero] at hz
  have hij : i = j := ht hz
  apply (M.compactDiagonal P).isNonZero_coe_root a
  funext U
  exact (he U).trans (by rw [hij,sub_self]; rfl)

end MatrixRealization
end ClassicalFPP.SectionNine
