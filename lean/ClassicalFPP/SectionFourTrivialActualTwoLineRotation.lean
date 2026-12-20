import ClassicalFPP.SectionFourTrivialActualWallRows
import ClassicalFPP.SectionFourTrivialWallRotationEigenvalue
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
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] lemma47_matrixDiagonal_nilpotent

private theorem submodule_eq_iSup_inf_integralWeightSpace
    {L V I : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing.IsNilpotent L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V] [FiniteDimensional ℂ V]
    (ω : I → L → ℂ) (hω : (⨆ β, weightSpace V (ω β)) = ⊤) (W : LieSubmodule ℂ L V) :
    W.toSubmodule = ⨆ β, W.toSubmodule ⊓ (weightSpace V (ω β)).toSubmodule := by
  have h := congrArg (fun S : LieSubmodule ℂ L V ↦ S.toSubmodule)
    (lieSubmodule_eq_iSup_inf_weightSpace ω hω W)
  simpa only [LieSubmodule.iSup_toSubmodule, LieSubmodule.inf_toSubmodule] using h

private theorem le_iSup_inf_eigenspace_of_weight_images
    {V T : Type} [AddCommGroup V] [Module ℂ V]
    (U : Submodule ℂ V) (W : T → Submodule ℂ V)
    (hU : U = ⨆ b, U ⊓ W b)
    (F : V →ₗ[ℂ] V) (hF : ∀ v ∈ U, F v ∈ U)
    (hFsurj : ∀ v ∈ U, ∃ u ∈ U, F u = v)
    (R : Module.End ℂ V) (Q : Set ℤ) (μ : T → ℤ)
    (hE : ∀ b v, v ∈ W b → R (F v) = (μ b : ℂ) • F v)
    (hQ : ∀ b v, v ∈ U → v ≠ 0 → v ∈ W b → μ b ∈ Q) :
    U ≤ ⨆ q : Q, U ⊓ R.eigenspace (q.val : ℂ) := by
  let P : Submodule ℂ V := ⨆ q : Q, U ⊓ R.eigenspace (q.val : ℂ)
  have hpre : U ≤ P.comap F := by
    rw [hU]
    apply iSup_le
    intro b v hv
    change F v ∈ P
    by_cases hz : v = 0
    · rw [hz, map_zero]
      exact P.zero_mem
    let q : Q := ⟨μ b, hQ b v hv.1 hz hv.2⟩
    exact Submodule.mem_iSup_of_mem
      (p := fun q : Q ↦ U ⊓ R.eigenspace (q.val : ℂ)) q
      ⟨hF v hv.1, Module.End.mem_eigenspace_iff.mpr (hE b v hv.2)⟩
  intro v hv
  obtain ⟨u, hu, rfl⟩ := hFsurj v hv
  exact hpre hu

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

private theorem twoLineWeightDifference_mem {u v x y A ε p : ℤ}
    (htrace : x + y = 2 * A - 2 + p + 2 * ε)
    (hspread : |x - y| ≤ u - v)
    (hdegree : (p = 0 ∧ (u - v = 0 ∨ u - v = 2)) ∨ (p = 1 ∧ u - v = 1)) :
    y - x ∈ (if p = 0 then {-2, 0, 2} else {-1, 1} : Set ℤ) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hspread
  rcases hdegree with ⟨hp, hd | hd⟩ | ⟨hp, hd⟩ <;>
    simp only [hp, if_true, one_ne_zero, if_false, Set.mem_insert_iff,
      Set.mem_singleton_iff] <;> omega

/-- The normalized rotation on a contributing two-line compact
constituent has integral weights in the three even or two odd positions
of the rank-one recurrence. The block trace gives the parity. -/
theorem twoLineWall_rotation_le_constituent_weightSpaces
    (τ : CompactType C) (label : I → G) (a : G) (ord : I → ℕ)
    (hord : ∀ i j, label i = label j → ord i = ord j → i = j)
    (U : Subrepresentation (matrixBlockPointRepresentation label τ.action)) (hU : IsAtom U)
    (f : Fin 2 ≃ {i : I // label i = a}) (horder : StrictMono (fun j ↦ ord (f j).val))
    (μ : I → ℤ) (u : U.toSubmodule) (hu : (u : Vec τ) ≠ 0)
    (hμ : (u : Vec τ) ∈ weightSpace (Vec τ) (weight μ))
    (hupper : ∀ i j, label i = label j → ord i < ord j →
      (originalCompactMatrixAction (r + 1) τ.action) (Matrix.single i j (1 : ℂ)) u = 0)
    (hspan : (⨆ β : I → ℤ, weightSpace (Vec τ) (weight β)) = ⊤)
    (A ε p : ℤ) (hp : p = 0 ∨ p = 1)
    (hrow : TrivialLineWallRowBounds A ε (2 * A - 2 + p) (fun j ↦ μ (f j).val)) :
    let i := (f 0).val
    let j := (f 1).val
    let R : Module.End ℂ (Vec τ) := Complex.I •
      (originalCompactMatrixAction (r + 1) τ.action)
        (Matrix.single j i (1 : ℂ) - Matrix.single i j 1)
    let allowed : Set ℤ := if p = 0 then {-2, 0, 2} else {-1, 1}
    U.toSubmodule ≤ ⨆ k : allowed, U.toSubmodule ⊓ R.eigenspace (k.val : ℂ) := by
  classical
  intro i j R allowed
  let α := originalCompactMatrixAction (r + 1) τ.action
  let ρ := matrixBlockPointRepresentation label τ.action
  have hij : label i = label j := (f 0).property.trans (f 1).property.symm
  have hne : i ≠ j := fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
    (f.injective (Subtype.ext h))
  have hfirst (k : I) (hk : label k = label i) : ord i ≤ ord k := by
    obtain ⟨q, hq⟩ := f.surjective ⟨k, hk.trans (f 0).property⟩
    rw [← show (f q).val = k from congrArg Subtype.val hq]
    exact horder.monotone (Fin.zero_le _)
  have hlast (k : I) (hk : label k = label j) : ord k ≤ ord j := by
    obtain ⟨q, hq⟩ := f.surjective ⟨k, hk.trans (f 1).property⟩
    rw [← show (f q).val = k from congrArg Subtype.val hq]
    exact horder.monotone (Fin.le_last _)
  let E := matrixBlockPointSubspaceEquiv label τ.action
  let L := E U
  let W : LieSubmodule ℂ D (Vec τ) :=
    { U.toSubmodule with
      lie_mem := fun {H} {v} hv ↦ matrixBlockPointRepresentation_lie_of_stable label
        τ.action U.toSubmodule (fun k _ hz ↦ U.apply_mem_toSubmodule k hz)
        H.val (fun a b hab ↦ H.property (fun he ↦ hab (congrArg label he))) v hv }
  have hallowed (β : I → ℤ) (z : Vec τ) (hzU : z ∈ U.toSubmodule)
      (hz : z ≠ 0) (hzβ : z ∈ weightSpace (Vec τ) (weight β)) : β j - β i ∈ allowed := by
    have htrace := matrixBlock_weight_trace_eq label ord hord L ((E.isAtom_iff U).mpr hU)
      μ (u : Vec τ) u.property hu hμ hupper β z hzU hz hzβ a
    have hsum (γ : I → ℤ) : (∑ k, if label k = a then γ k else 0) = γ i + γ j := by
      calc
        _ = ∑ k : {k : I // label k = a}, γ k.val := by
          rw [← Finset.sum_filter]
          exact Finset.sum_subtype (Finset.univ.filter (fun k : I ↦ label k = a))
            (fun k ↦ by simp) γ
        _ = ∑ k : Fin 2, γ (f k).val := (f.sum_comp _).symm
        _ = _ := Fin.sum_univ_two _
    rw [hsum, hsum] at htrace
    have ht : μ i + μ j = 2 * A - 2 + p + 2 * ε := by
      simpa only [Fin.sum_univ_two] using hrow.trace_eq
    have hb := matrixBlockPointSubrepresentation_abs_sub_le_spread τ label ord hord U hU
      μ (u : Vec τ) u.property hu hμ hupper β z hzU hz hzβ i j i j hij rfl hij.symm hne hne
      hfirst hlast
    exact twoLineWeightDifference_mem (htrace.trans ht) hb (hrow.twoLine hp)
  obtain ⟨k, hk⟩ := exists_matrixBlockPoint_rotation_conjugation label i j hne hij
  let g := matrixBlockPointsEmbedding label k
  let X : Matrix I I ℂ := Matrix.single j i 1 - Matrix.single i j 1
  let H : D := matrixDiagonalParameter (r + 1) fun x ↦
    (if x = i then 1 else 0) - (if x = j then 1 else 0)
  have hH : H.val = Matrix.single i i (1 : ℂ) - Matrix.single j j 1 := by
    ext a b
    by_cases he : a = b
    · subst b
      simp [H, matrixDiagonalParameter, Matrix.single_apply, eq_comm]
    · have hi : ¬(i = a ∧ i = b) := fun he' ↦ he (he'.1.symm.trans he'.2)
      have hj : ¬(j = a ∧ j = b) := fun he' ↦ he (he'.1.symm.trans he'.2)
      simp [H, matrixDiagonalParameter, Matrix.diagonal_apply_ne _ he, hi, hj]
  have hconj : g.val * (Complex.I • H.val) * (g⁻¹).val = X := by
    change (g⁻¹).val * X * g.val = Complex.I •
      (Matrix.single i i (1 : ℂ) - Matrix.single j j 1) at hk
    rw [hH, ← hk, ← mul_assoc, ← mul_assoc, g.mul_inv, one_mul, mul_assoc, g.mul_inv, mul_one]
  have hspec (β : I → ℤ) (z : Vec τ) (hz : z ∈ weightSpace (Vec τ) (weight β)) :
      R (ρ k z) = ((β j - β i : ℤ) : ℂ) • ρ k z := by
    have hval : (weight β) H = ((β i - β j : ℤ) : ℂ) := by
      change (∑ l, (β l : ℂ) * H.val l l) = _
      simp [H, matrixDiagonalParameter, mul_sub, mul_ite, Finset.sum_sub_distrib, Int.cast_sub]
    have he :
        α H.val z = ((β i - β j : ℤ) : ℂ) • z :=
      ((mem_weightSpace _ _).mp hz H).trans (congrArg (fun t : ℂ ↦ t • z) hval)
    have hcov := originalCompactMatrixAction_conjugate_atPoint (r + 1) τ.action g
      (Complex.I • H.val) z
    change α (g.val * (Complex.I • H.val) * (g⁻¹).val) (ρ k z) =
      ρ k (α (Complex.I • H.val) z) at hcov
    simp only [hconj, map_smul, LinearMap.smul_apply, he] at hcov
    change Complex.I • α X (ρ k z) = _
    rw [hcov, smul_smul, Complex.I_mul_I, neg_smul, one_smul, ← neg_smul, ← Int.cast_neg, neg_sub]
  have hspanU : U.toSubmodule = ⨆ β : I → ℤ,
      U.toSubmodule ⊓ (weightSpace (Vec τ) (weight β)).toSubmodule :=
    @submodule_eq_iSup_inf_integralWeightSpace D (Vec τ) (I → ℤ)
      _ _ (by infer_instance) _ _ _ _ (by infer_instance) (fun β ↦ weight β) hspan W
  exact le_iSup_inf_eigenspace_of_weight_images U.toSubmodule
    (fun β : I → ℤ ↦ (weightSpace (Vec τ) (weight β)).toSubmodule) hspanU (ρ k)
    (fun _ hz ↦ U.apply_mem_toSubmodule k hz)
    (fun z hz ↦ ⟨ρ k⁻¹ z, U.apply_mem_toSubmodule k⁻¹ hz, Representation.self_inv_apply ρ k z⟩)
    R allowed (fun β ↦ β j - β i) hspec hallowed

end ClassicalFPP.SectionFour
