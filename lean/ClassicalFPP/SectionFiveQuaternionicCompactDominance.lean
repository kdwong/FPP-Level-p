import ClassicalFPP.SectionFiveQuaternionicBottomInput
import ClassicalFPP.PositiveRootSubalgebraSigns
import ClassicalFPP.DominantCharacter

/-! Dominance of every nonnegative decreasing pair of original compact rows. -/

noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

private theorem minuscule_simple_coroot_nonneg {n : ℕ}
    (a : Weight (n + 1)) (ha : Antitone a)
    (γ : (minusculeCartan (I := Fin (n + 1))).root) (k : Fin (n + 1))
    (he : γ.val.toLinear = minusculeSimpleWeight k) :
    0 ≤ (minusculeRowWeight (fun i ↦ (a i : ℂ)) (IsKilling.coroot γ.val)).re := by
  revert he
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · intro he
    have hγ (T : minusculeCartan (I := Fin (n + 1))) :
        γ.val T = 2 * minusculeCartanCoordinate (Fin.last n) T := by
      simpa [minusculeSimpleWeight, smul_eq_mul] using LinearMap.congr_fun he T
    rw [minusculeRowWeight_long_coroot _ γ (Fin.last n) hγ]
    simp
  · intro he
    have hγ (T : minusculeCartan (I := Fin (n + 1))) : γ.val T =
        minusculeCartanCoordinate j.castSucc T - minusculeCartanCoordinate j.succ T := by
      simpa [minusculeSimpleWeight, show j.val + 1 < n + 1 by omega,
        Fin.orderSucc_castSucc] using LinearMap.congr_fun he T
    rw [minusculeRowWeight_difference_coroot _ γ j.castSucc j.succ
      (ne_of_lt j.castSucc_lt_succ) hγ]
    simp only [Complex.sub_re, Complex.natCast_re]
    exact sub_nonneg.mpr (by exact_mod_cast ha j.castSucc_lt_succ.le)

/-- A nonnegative decreasing symplectic row pairs nonnegatively with
every canonical coroot positive for the standard compact ordering. -/
theorem minusculeRowWeight_positive_coroot_nonneg {r : ℕ} (a : Weight r) (ha : Antitone a)
    (γ : (minusculeCartan (I := Fin r)).root)
    (hγ : 0 < (γ.val (minusculeStandardPositiveElement r)).re) :
    0 ≤ (minusculeRowWeight (fun i ↦ (a i : ℂ)) (IsKilling.coroot γ.val)).re := by
  classical
  cases r with
  | zero => simpa [minusculeStandardPositiveElement] using hγ
  | succ n =>
    obtain ⟨b, s, H, hcoord, hbase, _, hpositive⟩ := exists_minusculePositiveAlgebra n
    have hsign := positiveRootSubalgebra_root_signs_of_eq
      (minusculeCartan (I := Fin (n + 1))) H (minusculeStandardPositiveElement (n + 1))
      (hpositive.symm.trans (chosenMinusculeStandardPositiveElement_positiveAlgebra n))
    have hp : b.IsPos γ := ((hbase γ).trans (hsign γ)).mpr hγ
    apply pairing_nonneg_of_positive (IsKilling.rootSystem (minusculeCartan (I := Fin (n + 1)))) b ?_ hp
    intro i hi
    exact minuscule_simple_coroot_nonneg a ha i (s ⟨i, hi⟩) (hcoord ⟨i, hi⟩)

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "D" => originalQuaternionicCompactWeightData p q
local notation "E" => originalQuaternionicCompactCartanEquiv p q
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q
attribute [local irreducible] originalQuaternionicCompactWeightEquiv
  originalQuaternionicCompactCartanEquiv originalQuaternionicCompactRootEquiv

/-- Every positive compact coroot pairs nonnegatively with a nonnegative decreasing pair of rows. -/
theorem originalQuaternionicRowWeight_coroot_nonneg
    (a : Weight p) (b : Weight q) (ha : Antitone a) (hb : Antitone b)
    (γ : (originalQuaternionicCompactCartan p q).root)
    (hγ : 0 < (γ.val (originalQuaternionicStandardPositiveElement p q)).re) :
    0 ≤ (originalQuaternionicRowWeight p q a b (originalQuaternionicCompactCoroot p q γ)).re := by
  have hpos : (E) (originalQuaternionicStandardPositiveElement p q) =
      (minusculeStandardPositiveElement p, minusculeStandardPositiveElement q) :=
    (E).apply_symm_apply _
  have hweight (z : originalQuaternionicCompactCartan p q) :
      originalQuaternionicRowWeight p q a b z =
        minusculeRowWeight (fun i ↦ (a i : ℂ)) ((E) z).1 +
          minusculeRowWeight (fun j ↦ (b j : ℂ)) ((E) z).2 :=
    originalQuaternionicCompactWeightEquiv_apply p q _ _ z
  obtain ⟨r, rfl⟩ := (originalQuaternionicCompactRootEquiv p q).surjective γ
  cases r with
  | inl δ =>
    have he := (originalQuaternionicCompactRoot_inl_apply p q δ _).trans
      (congrArg (fun z ↦ δ.val z.1) hpos)
    have hp := (congrArg (fun z : ℂ ↦ 0 < z.re) he).mp hγ
    have hw : originalQuaternionicRowWeight p q a b
        (originalQuaternionicCompactCoroot p q (originalQuaternionicCompactRootEquiv p q (.inl δ))) =
        minusculeRowWeight (fun i ↦ (a i : ℂ)) (IsKilling.coroot δ.val) := by
      apply (hweight _).trans
      simpa only [map_zero, add_zero] using congrArg
        (fun z ↦ minusculeRowWeight (fun i ↦ (a i : ℂ)) z.1 +
          minusculeRowWeight (fun j ↦ (b j : ℂ)) z.2)
        (originalQuaternionicCompactCoroot_inl p q δ)
    exact (congrArg (fun z : ℂ ↦ 0 ≤ z.re) hw).mpr
      (minusculeRowWeight_positive_coroot_nonneg a ha δ hp)
  | inr δ =>
    have he := (originalQuaternionicCompactRoot_inr_apply p q δ _).trans
      (congrArg (fun z ↦ δ.val z.2) hpos)
    have hp := (congrArg (fun z : ℂ ↦ 0 < z.re) he).mp hγ
    have hw : originalQuaternionicRowWeight p q a b
        (originalQuaternionicCompactCoroot p q (originalQuaternionicCompactRootEquiv p q (.inr δ))) =
        minusculeRowWeight (fun j ↦ (b j : ℂ)) (IsKilling.coroot δ.val) := by
      apply (hweight _).trans
      simpa only [map_zero, zero_add] using congrArg
        (fun z ↦ minusculeRowWeight (fun i ↦ (a i : ℂ)) z.1 +
          minusculeRowWeight (fun j ↦ (b j : ℂ)) z.2)
        (originalQuaternionicCompactCoroot_inr p q δ)
    exact (congrArg (fun z : ℂ ↦ 0 ≤ z.re) hw).mpr
      (minusculeRowWeight_positive_coroot_nonneg b hb δ hp)

/-- Every nonnegative decreasing pair of rows is dominant for the actual
canonical compact coroots, independently of the chosen compatible Levi. -/
theorem originalQuaternionicRowWeight_compactDominant
    {B : Type} [CommRing B] [HopfAlgebra ℂ B] {Q : ProperThetaStableParabolic P B}
    (C : BottomLayerCartan D Q) (a : Weight p) (b : Weight q)
    (ha : Antitone a) (hb : Antitone b) :
    C.compactDominant (originalQuaternionicRowWeight p q a b) :=
  ⟨originalQuaternionicRowWeight_real a b,
    fun γ hγ ↦ originalQuaternionicRowWeight_coroot_nonneg p q a b ha hb γ hγ⟩

end ClassicalFPP.SectionFive
