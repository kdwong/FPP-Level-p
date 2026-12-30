import ClassicalFPP.SectionEightPairing
import ClassicalFPP.SectionEightFullRho
import ClassicalFPP.SectionEightNormal

/-! Dominance and the roots on the walls of the shifted weight. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionSeven
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {n : ℕ}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Fin n ⊕ Fin n
namespace StarCoordinates
variable (C : StarCoordinates D n)
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} (T : BottomLayerCartan D Q)
local notation "opp" => opposite (n := n)
local notation "color" => side (n := n)

variable [Nontrivial (Fin n)] {S : Sites (Fin n)}

theorem oriented_formula {i j : Fin n} (hij : i < j) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : Fin n → ℝ,
      D.weightForm (realCoordinateWeightMap C.basis x) (sumRoot C.basis (C.sign T) (i,j)) =
        a * (C.sign T i j * (x i + x j)) := by
  obtain ⟨a,ha,he⟩ := C.sum_formula T hij.ne
  refine ⟨a,ha,fun x ↦ ?_⟩
  rw [sumRoot,ofReal_scalar,map_smul,smul_eq_mul,he]
  ring

theorem root_sign {i j : Fin n} (hij : i < j)
    (hz : T.Dominant (fun _ ↦ True) (C.weight S.val)) :
    (C.sign T i j = 1 ∧ 0 ≤ S.val i + S.val j) ∨
      (C.sign T i j = -1 ∧ S.val i + S.val j ≤ 0) := by
  have hh := ((C.dominant_iff T _).mp hz).2.2 (i,j) ((mem_pairs _).mpr hij)
  obtain ⟨a,ha,he⟩ := C.oriented_formula T hij
  rw [weight,he] at hh
  have hb := nonneg_of_mul_nonneg_right hh ha
  unfold sign chamberSign at hb ⊢
  split at hb
  · rename_i hp
    left
    refine ⟨if_pos hp,?_⟩
    have h : 0 ≤ (S.val i : ℝ) + S.val j := by linarith
    exact_mod_cast h
  rename_i hp
  right
  refine ⟨if_neg hp,?_⟩
  have h : (S.val i : ℝ) + S.val j ≤ 0 := by linarith
  exact_mod_cast h

theorem signed_dominant (ho : StrictAnti S.val)
    (hz : T.Dominant (fun _ ↦ True) (C.weight S.val)) :
    T.Dominant (fun _ ↦ True) (realCoordinateWeightMap C.basis S.signedContent) := by
  rw [C.dominant_iff T]
  refine ⟨C.real_weight T _,?_,?_⟩
  · rintro ⟨i,j⟩ h
    have hij : i < j := (mem_pairs _).mp h
    obtain ⟨a,ha,he⟩ := C.difference_formula T hij.ne
    rw [difference,he]
    exact mul_nonneg ha.le (sub_nonneg.mpr (S.signed_mono (ho hij).le))
  rintro ⟨i,j⟩ h
  have hij : i < j := (mem_pairs _).mp h
  obtain ⟨a,ha,he⟩ := C.oriented_formula T hij
  rw [he]
  apply mul_nonneg ha.le
  rcases C.root_sign T hij hz with ⟨hs,hv⟩|⟨hs,hv⟩
  · rw [hs,one_mul]
    exact S.signed_sum_nonneg hv
  rw [hs,neg_one_mul]
  exact neg_nonneg.mpr (S.signed_sum_nonpos hv)

theorem signed_wall (t : Fin n × Fin n) (ht : t ∈ pairs n)
    (he : S.val t.1 + S.val t.2 = 0) :
    D.weightForm (realCoordinateWeightMap C.basis S.signedContent)
      (sumRoot C.basis (C.sign T) t) = 0 := by
  have hz := le_antisymm (S.signed_sum_nonpos he.le) (S.signed_sum_nonneg he.ge)
  obtain ⟨a,_,ha⟩ := C.oriented_formula T ((mem_pairs t).mp ht)
  rw [show t = (t.1,t.2) from rfl,ha,hz,mul_zero,mul_zero]

theorem signed_away (hz : T.Dominant (fun _ ↦ True) (C.weight S.val))
    (t : Fin n × Fin n) (ht : t ∈ pairs n) (he : S.val t.1 + S.val t.2 ≠ 0) :
    sumPolarity S t.1 t.2 = C.sign T t.1 t.2 := by
  rcases C.root_sign T ((mem_pairs _).mp ht) hz with ⟨hs,hv⟩|⟨hs,hv⟩
  · rw [sumPolarity,Sites.polarity,if_pos (lt_of_le_of_ne hv (Ne.symm he)),hs]
  rw [sumPolarity,Sites.polarity,if_neg (not_lt.mpr hv),if_pos (lt_of_le_of_ne hv he),hs]

end StarCoordinates
end ClassicalFPP.SectionEight
