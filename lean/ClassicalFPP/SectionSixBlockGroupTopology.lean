import ClassicalFPP.SectionSixUnitaryGroupTopology
import ClassicalFPP.SectionSixSpecialCentralizer
import Mathlib.Topology.Algebra.Group.Basic

/-! The full orthogonal rotation centralizer as a topological product. -/

noncomputable section
open Matrix Topology Langlands.RealCoveringGroups
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem continuous_matrix_submatrix {J K R : Type*} [TopologicalSpace R]
    (f : K → J) : Continuous (fun M : Matrix J J R ↦ M.submatrix f f) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply (f j) : Continuous (fun row : J → R ↦ row (f j))).comp
    (continuous_apply (f i) : Continuous (fun M : Matrix J J R ↦ M (f i)))

theorem continuous_matrix_fromBlocks_zero {Z K : Type*} :
    Continuous (fun p : Matrix Z Z ℝ × Matrix K K ℝ ↦ Matrix.fromBlocks p.1 0 0 p.2) := by
  apply continuous_pi
  rintro (i | i)
  all_goals apply continuous_pi
  all_goals rintro (j | j)
  · change Continuous (fun p : Matrix Z Z ℝ × Matrix K K ℝ ↦ p.1 i j)
    fun_prop
  · exact continuous_const
  · exact continuous_const
  · change Continuous (fun p : Matrix Z Z ℝ × Matrix K K ℝ ↦ p.2 i j)
    fun_prop

variable {Z B : Type*} [Fintype Z] [DecidableEq Z] [Fintype B] [DecidableEq B]
  {J : B → Type*} [∀ b, Fintype (J b)] [∀ b, DecidableEq (J b)]

/-- A full matrix block isomorphism has a continuous inverse given by the
zero block and the complex real-and-imaginary positive blocks. -/
def fullBlockGroupTopologicalEquiv (H₀ : Subgroup (Matrix Z Z ℝ)ˣ)
    (H : ∀ b, Subgroup (Matrix (J b) (J b) ℂ)ˣ)
    (Htotal : Subgroup (Matrix (Z ⊕ (Sigma J ⊕ Sigma J)) (Z ⊕ (Sigma J ⊕ Sigma J)) ℝ)ˣ)
    (e : (H₀ × ∀ b, H b) ≃* Htotal)
    (hf : ∀ x, (e x).val.val = Matrix.fromBlocks x.1.val.val 0 0
      (complexMatrixRealification (Matrix.blockDiagonal' (fun b ↦ (x.2 b).val.val)))) :
    (H₀ × ∀ b, H b) ≃ₜ* Htotal := by
  have he (g : Htotal) : Matrix.fromBlocks (e.symm g).1.val.val 0 0
      (complexMatrixRealification (Matrix.blockDiagonal' (fun b ↦ (e.symm g).2 b |>.val.val))) =
      g.val.val :=
    (hf (e.symm g)).symm.trans (congrArg (fun x : Htotal ↦ x.val.val) (e.apply_symm_apply g))
  have hzero (g : Htotal) : (e.symm g).1.val.val = g.val.val.toBlocks₁₁ := by
    exact congrArg Matrix.toBlocks₁₁ (he g)
  have hpos (g : Htotal) (b : B) : ((e.symm g).2 b).val.val =
      Matrix.blockDiag' (complexMatrixOfRealBlocks g.val.val.toBlocks₂₂) b := by
    have h := congrArg (fun M ↦ Matrix.blockDiag' (complexMatrixOfRealBlocks M.toBlocks₂₂) b) (he g)
    simpa only [Matrix.toBlocks_fromBlocks₂₂, complexMatrixOfRealBlocks_realification,
      Matrix.blockDiag'_blockDiagonal'] using h
  refine { __ := e, continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply continuous_matrix_subgroup_map _ _ e.map_inv
    simp_rw [hf]
    have h0 : Continuous (fun x : H₀ × ∀ b, H b ↦ x.1.val.val) :=
      (matrix_subgroup_val_continuous H₀).comp continuous_fst
    have hP : Continuous (fun x : H₀ × ∀ b, H b ↦ fun b ↦ (x.2 b).val.val) :=
      continuous_pi (fun b ↦ (matrix_subgroup_val_continuous (H b)).comp
        ((continuous_apply b).comp continuous_snd))
    have hR : Continuous (fun x : H₀ × ∀ b, H b ↦
        complexMatrixRealification (Matrix.blockDiagonal' (fun b ↦ (x.2 b).val.val))) :=
      continuous_complexMatrixRealification.comp ((continuous_complex_blockDiagonal (J := J)).comp hP)
    exact (continuous_matrix_fromBlocks_zero (Z := Z) (K := Sigma J ⊕ Sigma J)).comp (h0.prodMk hR)
  · change Continuous (fun g : Htotal ↦ ((e.symm g).1, (e.symm g).2))
    apply Continuous.prodMk
    · apply continuous_matrix_subgroup_map _ _ (fun g ↦ congrArg Prod.fst (e.symm.map_inv g))
      simp_rw [hzero]
      exact (continuous_matrix_submatrix (Sum.inl : Z → Z ⊕ (Sigma J ⊕ Sigma J))).comp
        (matrix_subgroup_val_continuous Htotal)
    · apply continuous_pi
      intro b
      apply continuous_matrix_subgroup_map _ _ (fun g ↦ congrFun
        (congrArg Prod.snd (e.symm.map_inv g)) b)
      simp_rw [hpos]
      have hM : Continuous (fun g : Htotal ↦ g.val.val.toBlocks₂₂) :=
        (continuous_matrix_submatrix (Sum.inr : Sigma J ⊕ Sigma J → Z ⊕ (Sigma J ⊕ Sigma J))).comp
          (matrix_subgroup_val_continuous Htotal)
      exact (continuous_matrix_submatrix (fun i : J b ↦ (⟨b, i⟩ : Sigma J))).comp
        (continuous_complexMatrixOfRealBlocks.comp hM)

def orthogonalAllBlocksGroupTopologicalEquiv (D₀ : Matrix Z Z ℝ)
    (D : ∀ b, Matrix (J b) (J b) ℝ) (c : B → ℝ)
    (hc : Function.Injective c) (hpos : ∀ b, 0 < c b) :
    (starFormPreservingUnits D₀ × ∀ b, unitarySignatureGroup (D b)) ≃ₜ*
      orthogonalMatrixCentralizerGroup (fullRotationForm D₀ D) (fullRotationOperator c) :=
  fullBlockGroupTopologicalEquiv _ _ _ (orthogonalAllBlocksGroupEquiv D₀ D c hc hpos)
    (orthogonalAllBlocksGroupEquiv_apply D₀ D c hc hpos)

def specialOrthogonalAllBlocksTopologicalEquiv (D₀ : Matrix Z Z ℝ)
    (D : ∀ b, Matrix (J b) (J b) ℝ) (hD : ∀ b, (D b).det ≠ 0)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b) :
    (realSpecialOrthogonalGroup D₀ × ∀ b, unitarySignatureGroup (D b)) ≃ₜ*
      specialOrthogonalMatrixCentralizerGroup (fullRotationForm D₀ D) (fullRotationOperator c) :=
  fullBlockGroupTopologicalEquiv _ _ _ (specialOrthogonalAllBlocksEquiv D₀ D hD c hc hpos)
    (specialOrthogonalAllBlocksEquiv_apply D₀ D hD c hc hpos)

theorem topologicalGroupEquiv_mem_identity_component_iff {G H : Type*}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (e : G ≃ₜ* H) (x : G) : e x ∈ connectedComponent (1 : H) ↔ x ∈ connectedComponent (1 : G) := by
  constructor
  · intro hx
    have h := e.symm.continuous.mapsTo_connectedComponent (1 : H) hx
    change e.symm (e x) ∈ connectedComponent (e.symm 1) at h
    rwa [e.symm_apply_apply, map_one] at h
  · intro hx
    have h := e.continuous.mapsTo_connectedComponent (1 : G) hx
    change e x ∈ connectedComponent (e 1) at h
    rwa [map_one] at h

theorem orthogonalAllBlocks_identity_component_iff (D₀ : Matrix Z Z ℝ)
    (D : ∀ b, Matrix (J b) (J b) ℝ) (c : B → ℝ)
    (hc : Function.Injective c) (hpos : ∀ b, 0 < c b)
    (g : starFormPreservingUnits D₀ × ∀ b, unitarySignatureGroup (D b)) :
    orthogonalAllBlocksGroupEquiv D₀ D c hc hpos g ∈ connectedComponent 1 ↔
      g.1 ∈ connectedComponent 1 ∧ ∀ b, g.2 b ∈ connectedComponent 1 := by
  change (orthogonalAllBlocksGroupTopologicalEquiv D₀ D c hc hpos) g ∈ connectedComponent 1 ↔ _
  refine (topologicalGroupEquiv_mem_identity_component_iff
    (orthogonalAllBlocksGroupTopologicalEquiv D₀ D c hc hpos) g).trans ?_
  rw [show (1 : starFormPreservingUnits D₀ × ∀ b, unitarySignatureGroup (D b)) = (1, 1) from rfl,
    connectedComponent_prod, connectedComponent_pi]
  simp only [Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies, Pi.one_apply]

theorem specialOrthogonalAllBlocks_identity_component_iff (D₀ : Matrix Z Z ℝ)
    (D : ∀ b, Matrix (J b) (J b) ℝ) (hD : ∀ b, (D b).det ≠ 0)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b)
    (g : realSpecialOrthogonalGroup D₀ × ∀ b, unitarySignatureGroup (D b)) :
    specialOrthogonalAllBlocksEquiv D₀ D hD c hc hpos g ∈ connectedComponent 1 ↔
      g.1 ∈ connectedComponent 1 ∧ ∀ b, g.2 b ∈ connectedComponent 1 := by
  change (specialOrthogonalAllBlocksTopologicalEquiv D₀ D hD c hc hpos) g ∈ connectedComponent 1 ↔ _
  refine (topologicalGroupEquiv_mem_identity_component_iff
    (specialOrthogonalAllBlocksTopologicalEquiv D₀ D hD c hc hpos) g).trans ?_
  rw [show (1 : realSpecialOrthogonalGroup D₀ × ∀ b, unitarySignatureGroup (D b)) = (1, 1) from rfl,
    connectedComponent_prod, connectedComponent_pi]
  simp only [Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies, Pi.one_apply]

end ClassicalFPP.SectionSix
