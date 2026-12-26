import ClassicalFPP.NestedBlockFlag

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

open Matrix Langlands.RealCoveringGroups
open scoped Matrix.Norms.Operator

namespace ClassicalFPP.MatrixNormalization

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "P[" m "]" => cocharacterMatrixStabilizer (B := ℝ) (m)
local notation "L[" m "]" => typeAParabolicLeviSubgroup (m)
local notation "r[" m "]" => typeAParabolicLeviRetraction (m)

theorem matrixLevi_mem_iff (m : J → ℤ) (g : GL J ℝ) :
    g ∈ L[m] ↔ ∀ i j, m i ≠ m j → g.val i j = 0 := by
  change (g.val.BlockTriangular (fun i ↦ -m i) ∧
    g.val.BlockTriangular (fun i ↦ -(-m i))) ↔ _
  constructor
  · rintro ⟨h, h'⟩ i j hij
    rcases lt_or_gt_of_ne hij with he | he
    · exact h (neg_lt_neg he)
    · exact h' (by simpa only [neg_neg] using he)
  · intro h
    refine ⟨fun i j hij ↦ h i j ?_, fun i j hij ↦ h i j ?_⟩ <;>
      exact fun he ↦ (lt_irrefl _) (by simpa only [he] using hij)

theorem matrixLevi_le_of_refines (m n : J → ℤ)
    (h : ∀ i j, n i = n j → m i = m j) : L[n] ≤ L[m] := by
  intro g hg
  apply (matrixLevi_mem_iff m g).mpr
  intro i j hij
  exact (matrixLevi_mem_iff n g).mp hg i j (fun hn ↦ hij (h i j hn))

theorem matrixRetraction_mem_parabolic (m n : J → ℤ) (g : P[m]) (hg : g.val ∈ P[n]) :
    (r[m] g).val ∈ P[n] := by
  change (r[m] g).val.val.BlockTriangular (fun i ↦ -n i)
  intro i j hij
  rw [typeAParabolicLeviRetraction_apply]
  split
  · exact hg hij
  · rfl

/-- The original fine parabolic intersected with the original outer Levi. -/
def matrixParabolicInLevi (m n : J → ℤ) : Subgroup L[m] := (P[n]).comap (L[m]).subtype

local notation "D[" m "," n "]" => ↥(matrixParabolicInLevi (m) (n))

/-- Restriction of the original outer Levi retraction to the fine parabolic. -/
def matrixStageProjection (m n : J → ℤ) (hP : P[n] ≤ P[m]) : P[n] →* D[m,n] :=
  ((r[m]).comp (Subgroup.inclusion hP)).codRestrict (matrixParabolicInLevi m n)
    (fun g ↦ matrixRetraction_mem_parabolic m n (Subgroup.inclusion hP g) g.property)

/-- Restriction of the original fine Levi retraction to the intermediate parabolic. -/
def matrixStageRetraction (m n : J → ℤ) : D[m,n] →* L[n] :=
  (r[n]).comp ((L[m]).subtype.subgroupComap P[n])

/-- The original fine Levi inclusion into the intermediate parabolic. -/
def matrixStageSection (m n : J → ℤ) (h : ∀ i j, n i = n j → m i = m j) :
    L[n] →* D[m,n] :=
  (Subgroup.inclusion (matrixLevi_le_of_refines m n h)).codRestrict
    (matrixParabolicInLevi m n) (fun l ↦ l.property.1)

theorem matrixStageRetraction_projection (m n : J → ℤ) (hP : P[n] ≤ P[m])
    (h : ∀ i j, n i = n j → m i = m j) :
    (matrixStageRetraction m n).comp (matrixStageProjection m n hP) = r[n] := by
  apply MonoidHom.ext
  intro g
  apply Subtype.ext
  apply Units.ext
  apply Matrix.ext
  intro i j
  change (r[n] ⟨(r[m] (Subgroup.inclusion hP g)).val,
    matrixRetraction_mem_parabolic m n (Subgroup.inclusion hP g) g.property⟩).val.val i j =
      (r[n] g).val.val i j
  rw [typeAParabolicLeviRetraction_apply, typeAParabolicLeviRetraction_apply,
    typeAParabolicLeviRetraction_apply]
  by_cases hn : n i = n j
  · rw [if_pos hn, if_pos (h i j hn), if_pos hn]
    rfl
  · rw [if_neg hn, if_neg hn]

theorem matrixStageRetraction_section (m n : J → ℤ)
    (h : ∀ i j, n i = n j → m i = m j) :
    (matrixStageRetraction m n).comp (matrixStageSection m n h) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro l
  exact DFunLike.congr_fun (typeAParabolicLeviRetraction_comp_inclusion n) l

theorem matrixStageProjection_surjective (m n : J → ℤ) (hP : P[n] ≤ P[m]) :
    Function.Surjective (matrixStageProjection m n hP) := by
  intro d
  refine ⟨(L[m]).subtype.subgroupComap P[n] d, ?_⟩
  apply Subtype.ext
  exact DFunLike.congr_fun (typeAParabolicLeviRetraction_comp_inclusion m) d.val

variable {A D B C : Type*} [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]
  [Fintype B] [LinearOrder B] [Fintype C] [LinearOrder C]

theorem nestedBlockWeights_refines_outer (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) (i j : J)
    (h : nestedBlockWeights e f i = nestedBlockWeights e f j) :
    typeATwoBlockWeights e i = typeATwoBlockWeights e j := by
  obtain ⟨x, rfl⟩ := e.symm.surjective i
  obtain ⟨y, rfl⟩ := e.symm.surjective j
  rcases x with a | d <;> rcases y with a' | d'
  · simp [typeATwoBlockWeights]
  · cases hf : f d' <;> simp [nestedBlockWeights, typeATwoBlockWeights, hf] at h
  · cases hf : f d <;> simp [nestedBlockWeights, typeATwoBlockWeights, hf] at h
  · simp [typeATwoBlockWeights]

/-- The original nested subgroup is exactly the inverse image of the original
intermediate parabolic under the original outer Levi retraction. -/
theorem matrixStageProjection_nested_preimage (e : J ≃ A ⊕ D) (f : D ≃ B ⊕ C) :
    (matrixParabolicInLevi (typeATwoBlockWeights e) (nestedBlockWeights e f)).comap
      (r[typeATwoBlockWeights e]) = nestedBlockParabolic e f := by
  ext g
  let m := typeATwoBlockWeights e
  let s : L[m] →* P[m] := Subgroup.inclusion (show L[m] ≤ P[m] from inf_le_left)
  have he := mem_nestedBlockParabolic_iff_flag e f (s (r[m] g))
  change s (r[m] g) ∈ nestedBlockParabolic e f ↔
    (r[m] g).val ∈ P[nestedBlockWeights e f] at he
  change (r[m] g).val ∈ P[nestedBlockWeights e f] ↔ g ∈ nestedBlockParabolic e f
  rw [← he]
  change ((typeATwoBlockLeviMulEquiv e).symm (r[m] (s (r[m] g)))).2 ∈
      P[typeATwoBlockWeights f] ↔
    ((typeATwoBlockLeviMulEquiv e).symm (r[m] g)).2 ∈ P[typeATwoBlockWeights f]
  have hr := DFunLike.congr_fun (typeAParabolicLeviRetraction_comp_inclusion m) (r[m] g)
  change r[m] (s (r[m] g)) = r[m] g at hr
  rw [hr]

end ClassicalFPP.MatrixNormalization
