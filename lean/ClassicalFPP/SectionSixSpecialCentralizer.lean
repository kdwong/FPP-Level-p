import ClassicalFPP.SectionSixFullCentralizer

/-! The special orthogonal centralizer and its zero-space special factor. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionSix

def realSpecialOrthogonalGroup {J : Type*} [Fintype J] [DecidableEq J]
    (D : Matrix J J ℝ) : Subgroup (Matrix J J ℝ)ˣ :=
  starFormPreservingUnits D ⊓
    (Units.map (Matrix.detMonoidHom : Matrix J J ℝ →* ℝ)).ker

theorem mem_realSpecialOrthogonalGroup_iff {J : Type*} [Fintype J] [DecidableEq J]
    (D : Matrix J J ℝ) (g : (Matrix J J ℝ)ˣ) :
    g ∈ realSpecialOrthogonalGroup D ↔
      (g : Matrix J J ℝ)ᵀ * D * (g : Matrix J J ℝ) = D ∧ (g : Matrix J J ℝ).det = 1 := by
  constructor
  · intro h
    exact ⟨h.1, congrArg Units.val h.2⟩
  · rintro ⟨hform, hdet⟩
    exact ⟨hform, Units.ext hdet⟩

def specialOrthogonalMatrixCentralizerGroup {J : Type*} [Fintype J] [DecidableEq J]
    (D T : Matrix J J ℝ) : Subgroup (Matrix J J ℝ)ˣ :=
  realSpecialOrthogonalGroup D ⊓ unitsCentralizer T

variable {Z B : Type*} [Fintype Z] [DecidableEq Z] [Fintype B] [DecidableEq B]
  {I : B → Type*} [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]

def specialOrthogonalAllBlocksHom (D₀ : Matrix Z Z ℝ)
    (D : ∀ b, Matrix (I b) (I b) ℝ) (hD : ∀ b, (D b).det ≠ 0)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b) :
    (realSpecialOrthogonalGroup D₀ × ∀ b, unitarySignatureGroup (D b)) →*
      specialOrthogonalMatrixCentralizerGroup (fullRotationForm D₀ D) (fullRotationOperator c) where
  toFun g := by
    let g' : starFormPreservingUnits D₀ × ∀ b, unitarySignatureGroup (D b) :=
      (⟨g.1.val, g.1.property.1⟩, g.2)
    let m := orthogonalAllBlocksGroupEquiv D₀ D c hc hpos g'
    have hm : m.val ∈ realSpecialOrthogonalGroup (fullRotationForm D₀ D) := by
      apply (mem_realSpecialOrthogonalGroup_iff _ _).mpr
      refine ⟨m.property.1, ?_⟩
      rw [show (m.val : Matrix (Z ⊕ (Sigma I ⊕ Sigma I))
        (Z ⊕ (Sigma I ⊕ Sigma I)) ℝ).det = (g.1.val : Matrix Z Z ℝ).det from
        orthogonalAllBlocksGroupEquiv_det D₀ D hD c hc hpos g']
      exact (mem_realSpecialOrthogonalGroup_iff D₀ g.1.val).mp g.1.property |>.2
    exact ⟨m.val, hm, m.property.2⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    change Matrix.fromBlocks (1 : Matrix Z Z ℝ) 0 0
      (complexMatrixRealification (Matrix.blockDiagonal' (fun b ↦ (1 : Matrix (I b) (I b) ℂ)))) = 1
    rw [show Matrix.blockDiagonal' (fun b ↦ (1 : Matrix (I b) (I b) ℂ)) = 1 from
      Matrix.blockDiagonal'_one, map_one]
    exact (Matrix.fromBlocks_one : Matrix.fromBlocks (1 : Matrix Z Z ℝ) 0 0
      (1 : Matrix (Sigma I ⊕ Sigma I) (Sigma I ⊕ Sigma I) ℝ) = 1)
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    change Matrix.fromBlocks ((g.1.val : Matrix Z Z ℝ) * (h.1.val : Matrix Z Z ℝ)) 0 0
      (complexMatrixRealification (Matrix.blockDiagonal' (fun b ↦
        ((g.2 b).val : Matrix (I b) (I b) ℂ) * ((h.2 b).val : Matrix (I b) (I b) ℂ)))) =
      Matrix.fromBlocks (g.1.val : Matrix Z Z ℝ) 0 0
        (complexMatrixRealification (Matrix.blockDiagonal' (fun b ↦ ((g.2 b).val : Matrix (I b) (I b) ℂ)))) *
      Matrix.fromBlocks (h.1.val : Matrix Z Z ℝ) 0 0
        (complexMatrixRealification (Matrix.blockDiagonal' (fun b ↦ ((h.2 b).val : Matrix (I b) (I b) ℂ))))
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
    rw [← map_mul, ← Matrix.blockDiagonal'_mul]

theorem specialOrthogonalAllBlocksHom_bijective (D₀ : Matrix Z Z ℝ)
    (D : ∀ b, Matrix (I b) (I b) ℝ) (hD : ∀ b, (D b).det ≠ 0)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b) :
    Function.Bijective (specialOrthogonalAllBlocksHom D₀ D hD c hc hpos) := by
  let e := orthogonalAllBlocksGroupEquiv D₀ D c hc hpos
  constructor
  · intro g h he
    have heval : ((specialOrthogonalAllBlocksHom D₀ D hD c hc hpos g).val :
        (Matrix (Z ⊕ (Sigma I ⊕ Sigma I)) (Z ⊕ (Sigma I ⊕ Sigma I)) ℝ)ˣ) =
        (specialOrthogonalAllBlocksHom D₀ D hD c hc hpos h).val :=
      congrArg (fun a : specialOrthogonalMatrixCentralizerGroup
        (fullRotationForm D₀ D) (fullRotationOperator c) ↦ a.val) he
    have he' : e (⟨g.1.val, g.1.property.1⟩, g.2) =
        e (⟨h.1.val, h.1.property.1⟩, h.2) :=
      Subtype.ext heval
    have hgh := e.injective he'
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun a ↦ a.1.val) hgh)
    · exact congrArg (fun a : starFormPreservingUnits D₀ ×
        ∀ b, unitarySignatureGroup (D b) ↦ a.2) hgh
  · intro g
    let g' : orthogonalMatrixCentralizerGroup (fullRotationForm D₀ D) (fullRotationOperator c) :=
      ⟨g.val, g.property.1.1, g.property.2⟩
    obtain ⟨u, hu⟩ := e.surjective g'
    have hzero : (u.1.val : Matrix Z Z ℝ).det = 1 := by
      rw [← orthogonalAllBlocksGroupEquiv_det D₀ D hD c hc hpos u]
      change (e u).val.val.det = 1
      rw [hu]
      exact (mem_realSpecialOrthogonalGroup_iff _ g.val).mp g.property.1 |>.2
    have hu₀ : u.1.val ∈ realSpecialOrthogonalGroup D₀ :=
      (mem_realSpecialOrthogonalGroup_iff D₀ u.1.val).mpr ⟨u.1.property, hzero⟩
    refine ⟨(⟨u.1.val, hu₀⟩, u.2), Subtype.ext ?_⟩
    exact congrArg (fun a : orthogonalMatrixCentralizerGroup
      (fullRotationForm D₀ D) (fullRotationOperator c) ↦ a.val) hu

def specialOrthogonalAllBlocksEquiv (D₀ : Matrix Z Z ℝ)
    (D : ∀ b, Matrix (I b) (I b) ℝ) (hD : ∀ b, (D b).det ≠ 0)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b) :
    (realSpecialOrthogonalGroup D₀ × ∀ b, unitarySignatureGroup (D b)) ≃*
      specialOrthogonalMatrixCentralizerGroup (fullRotationForm D₀ D) (fullRotationOperator c) :=
  MulEquiv.ofBijective (specialOrthogonalAllBlocksHom D₀ D hD c hc hpos)
    (specialOrthogonalAllBlocksHom_bijective D₀ D hD c hc hpos)

theorem specialOrthogonalAllBlocksEquiv_apply (D₀ : Matrix Z Z ℝ)
    (D : ∀ b, Matrix (I b) (I b) ℝ) (hD : ∀ b, (D b).det ≠ 0)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b)
    (g : realSpecialOrthogonalGroup D₀ × ∀ b, unitarySignatureGroup (D b)) :
    ((specialOrthogonalAllBlocksEquiv D₀ D hD c hc hpos g).val :
        Matrix (Z ⊕ (Sigma I ⊕ Sigma I)) (Z ⊕ (Sigma I ⊕ Sigma I)) ℝ) =
      Matrix.fromBlocks (g.1.val : Matrix Z Z ℝ) 0 0
        (Langlands.RealCoveringGroups.complexMatrixRealification (Matrix.blockDiagonal'
          (fun b ↦ ((g.2 b).val : Matrix (I b) (I b) ℂ)))) := rfl

end ClassicalFPP.SectionSix
