import ClassicalFPP.SectionNineRealMatrices

/-! Compact root spaces of the real special linear group.
The two matrix units in the compact projection are distinct precisely
away from the anti-diagonal relative to the orthogonal form. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices
variable (C : Matrices D n odd)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

theorem unit_brackets {i j : J} {X : 𝔤} (hX : C.phi X = Matrix.single i j 1) (T : D.h) :
    ⁅T.val.val,X⁆ = (C.coord i - C.coord j) T • X ∧
    ⁅T.val.val,θ X⁆ = (C.coord i - C.coord j) T • θ X := by
  have hb : ⁅((T : P.k) : 𝔤),X⁆ = (C.coord i - C.coord j) T • X := by
    apply C.injective
    ext k l
    rw [C.bracket,map_smul,Matrix.smul_apply,smul_eq_mul,hX,
      LinearMap.sub_apply,C.coord_eval,C.coord_eval]
    by_cases hk : k = i
    · subst k
      by_cases hl : l = j
      · subst l; rfl
      simp [Matrix.single_apply,Ne.symm hl]
    simp [Matrix.single_apply,Ne.symm hk]
  have he := congrArg (θ) hb
  rw [LieEquiv.map_lie,(cartan_compact_iff_complexTheta_fixed P _).mp T.val.property,
    map_smul] at he
  exact ⟨hb,he⟩

theorem compact_root {i j : J} (hij : i ≠ j) (ho : i ≠ opposite j)
    (hd : C.coord i - C.coord j ≠ 0) :
    ∃ α : D.h.root, α.val.toLinear = C.coord i - C.coord j := by
  obtain ⟨X,hX⟩ := C.units i j hij
  have hk : X + θ X ∈ P.k := by
    rw [cartan_compact_iff_complexTheta_fixed P, map_add,
      parabolic_complexTheta_involutive (P := P) X, add_comm]
  let Y : P.k := ⟨X + θ X,hk⟩
  have hY : Y ≠ 0 := by
    intro h
    have he : C.phi (X + θ X) i j = 0 := by
      change C.phi Y.val i j = 0
      rw [h]
      exact congrArg (fun M : Matrix J J ℂ ↦ M i j) (map_zero C.phi)
    rw [map_add, Matrix.add_apply,C.theta,hX] at he
    simp [Matrix.single_apply,ho,Ne.symm ho] at he
  have heig : Y ∈ weightSpace P.k ((C.coord i - C.coord j) : D.h → ℂ) := by
    rw [mem_weightSpace]
    intro T
    obtain ⟨hx,hθ⟩ := C.unit_brackets hX T
    apply Subtype.ext
    change LieAlgebra.ad ℂ 𝔤 T.val.val (X + θ X) = (C.coord i - C.coord j) T • (X + θ X)
    rw [map_add,smul_add]
    exact congrArg₂ (· + ·) hx hθ
  let χ : LieModule.Weight ℂ D.h P.k := ⟨C.coord i - C.coord j, fun hz ↦ hY (by
    simpa only [hz,LieSubmodule.mem_bot] using weightSpace_le_genWeightSpace P.k
      ((C.coord i - C.coord j) : D.h → ℂ) heig)⟩
  have hχ : χ.IsNonZero := by
    intro hz
    exact hd (LinearMap.ext (fun T ↦ congrFun hz T))
  exact ⟨⟨χ,by simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ,
    true_and] using hχ⟩,rfl⟩

theorem difference_root {i j : Fin n} (h : i ≠ j) :
    ∃ α : D.h.root, α.val.toLinear = weight C.q (axis i - axis j) := by
  rw [map_sub]
  apply C.compact_root (i := .inr (.inl i)) (j := .inr (.inl j))
    (by simp [h]) (by simp [opposite])
  change weight C.q (axis i) - weight C.q (axis j) ≠ 0
  intro he
  have hh := LinearMap.congr_fun he (TypeC.diag C.q (axis i))
  simp only [LinearMap.sub_apply,LinearMap.neg_apply,C.axis_eval,LinearMap.zero_apply,
    TypeC.diag,LinearEquiv.apply_symm_apply] at hh
  simp [axis,h,h.symm] at hh

theorem sum_root {i j : Fin n} (h : i ≠ j) :
    ∃ α : D.h.root, α.val.toLinear = weight C.q (axis i + axis j) := by
  rw [map_add,← sub_neg_eq_add]
  apply C.compact_root (i := .inr (.inl i)) (j := .inr (.inr j))
    (by simp) (by simp [opposite,h])
  change weight C.q (axis i) - -weight C.q (axis j) ≠ 0
  intro he
  have hh := LinearMap.congr_fun he (TypeC.diag C.q (axis i))
  simp only [LinearMap.sub_apply,LinearMap.neg_apply,C.axis_eval,LinearMap.zero_apply,
    TypeC.diag,LinearEquiv.apply_symm_apply] at hh
  simp [axis,h,h.symm] at hh

theorem short_root (ho : odd = true) (i : Fin n) :
    ∃ α : D.h.root, α.val.toLinear = weight C.q (axis i) := by
  let l : Fin odd.toNat := ⟨0, by simp [ho]⟩
  have he : C.coord (.inr (.inl i)) - C.coord (.inl l) = weight C.q (axis i) := by
    simp [coord]
  rw [← he]
  apply C.compact_root (by simp) (by simp [opposite])
  rw [he]
  intro h
  have hh := LinearMap.congr_fun h (TypeC.diag C.q (axis i))
  rw [C.axis_eval,LinearMap.zero_apply] at hh
  simp [TypeC.diag,axis] at hh


end Matrices
end TypeBD
end ClassicalFPP.SectionNine
