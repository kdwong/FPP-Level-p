import ClassicalFPP.SectionFourTrivialAlgebraicRankOne
import ClassicalFPP.OrdinaryCompactReciprocity

/-! Evaluation of the normalized rank-one exchange with an arbitrary spectator fibre. -/

noncomputable section

open Matrix LieAlgebra
open scoped Matrix
set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance] LieRing.ofAssociativeRing

section Evaluation

variable {V C : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup C] [Module ℂ C]
  (Γ : planeLie →ₗ⁅ℂ⁆ Module.End ℂ V) (ε : V →ₗ[ℂ] C) (u : ℂ)

/-- In normalized triangular evaluation the two compact root operators
have coefficients $(u+1+q)/2$ and $(u+1-q)/2$ on compact weight $q$.
The assertion holds with values in the full inducing fibre. -/
theorem twoLine_evaluation_root_operators
    (hp : ∀ Y : planeLie, Y.val 1 0 = 0 → ε.comp (Γ Y) = ((u + 1) * Y.val 0 0) • ε)
    (q : ℂ) (v : V) (hv : Γ planeH v = q • v) :
    ε (Γ planeE v) = ((u + 1 + q) / 2) • ε v ∧
    ε (Γ planeF v) = ((u + 1 - q) / 2) • ε v := by
  have hsum := LinearMap.congr_fun (hp (planeE + planeF) (by
    change Complex.I / 2 + -Complex.I / 2 = 0
    ring)) v
  have hdiag : (planeE + planeF).val 0 0 = 1 := by
    change (1 : ℂ) / 2 + 1 / 2 = 1
    ring
  simp only [hdiag, mul_one, LinearMap.comp_apply, LinearMap.smul_apply, map_add,
    LinearMap.add_apply] at hsum
  have hdiff := LinearMap.congr_fun (hp (planeE - planeF - planeH) (by
    change Complex.I / 2 - (-Complex.I / 2) - Complex.I = 0
    ring)) v
  have hdiag' : (planeE - planeF - planeH).val 0 0 = 0 := by
    change (1 : ℂ) / 2 - 1 / 2 - 0 = 0
    ring
  simp only [hdiag', mul_zero, zero_smul, LinearMap.comp_apply, LinearMap.smul_apply, map_sub,
    LinearMap.sub_apply, hv, map_smul] at hdiff
  have hdiff' := sub_eq_zero.mp hdiff
  have hcoef : (2 : ℂ) ≠ 0 := by norm_num
  constructor
  · apply (smul_right_injective C hcoef)
    change (2 : ℂ) • ε (Γ planeE v) = (2 : ℂ) • (((u + 1 + q) / 2) • ε v)
    rw [smul_smul, show (2 : ℂ) * ((u + 1 + q) / 2) = (u + 1) + q by ring, add_smul,
      ← hsum, ← hdiff', two_smul]
    abel
  · apply (smul_right_injective C hcoef)
    change (2 : ℂ) • ε (Γ planeF v) = (2 : ℂ) • (((u + 1 - q) / 2) • ε v)
    rw [smul_smul, show (2 : ℂ) * ((u + 1 - q) / 2) = (u + 1) - q by ring, sub_smul,
      ← hsum, ← hdiff', two_smul]
    abel

private theorem twoLine_raise_weight (q : ℂ) (v : V) (h : Γ planeH v = q • v) :
    Γ planeH (Γ planeE v) = (q + 2) • Γ planeE v := by
  have e := DFunLike.congr_fun (congrArg Γ (plane_sl2.lie_h_e_smul ℂ)) v
  simp only [LieHom.map_lie, map_smul, Ring.lie_def, Module.End.mul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, h] at e
  have he := sub_eq_iff_eq_add.mp e
  rw [he, add_smul, add_comm]

private theorem twoLine_lower_weight (q : ℂ) (v : V) (h : Γ planeH v = q • v) :
    Γ planeH (Γ planeF v) = (q - 2) • Γ planeF v := by
  have e := DFunLike.congr_fun (congrArg Γ (plane_sl2.lie_lie_smul_f ℂ)) v
  simp only [LieHom.map_lie, map_smul, Ring.lie_def, Module.End.mul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, h, map_neg, LinearMap.neg_apply] at e
  rw [sub_eq_iff_eq_add.mp e, sub_eq_add_neg, add_smul, add_comm, neg_smul]

end Evaluation

/-- On the allowable compact weights, the kernel of a normalized
algebraic two-line exchange has zero inducing evaluation. The inducing
fibre may contain arbitrary spectator factors. -/
theorem twoLine_wall_kernel_evaluation
    {V W C : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup C] [Module ℂ C]
    (Γ : planeLie →ₗ⁅ℂ⁆ Module.End ℂ V) (Γ' : planeLie →ₗ⁅ℂ⁆ Module.End ℂ W)
    (ε : V →ₗ[ℂ] C) (ε' : W →ₗ[ℂ] C) (u : ℂ) (a : ℤ) (ha : a = 0 ∨ a = 1)
    (hu : u ≠ 0) (hu₁ : u ≠ 1)
    (hp : ∀ Y : planeLie, Y.val 1 0 = 0 → ε.comp (Γ Y) = ((u + 1) * Y.val 0 0) • ε)
    (A : V →ₗ[ℂ] W) (hA : ∀ Y v, A (Γ Y v) = Γ' Y (A v))
    (hnorm : ∀ v, Γ planeH v = (a : ℂ) • v → ε' (A v) = ε v)
    (q : ℤ) (hq : q ∈ if a = 0 then ({-2, 0, 2} : Set ℤ) else {-1, 1})
    (v : V) (hv : Γ planeH v = (q : ℂ) • v) (hAv : A v = 0) : ε v = 0 := by
  have hr : A (Γ planeE v) = 0 := by rw [hA, hAv, map_zero]
  have hf : A (Γ planeF v) = 0 := by rw [hA, hAv, map_zero]
  obtain ⟨he, hl⟩ := twoLine_evaluation_root_operators Γ ε u hp (q : ℂ) v hv
  have cancel (c : ℂ) (hc : c ≠ 0) (h : c • ε v = 0) : ε v = 0 :=
    (smul_eq_zero.mp h).resolve_left hc
  rcases ha with rfl | rfl
  · simp only [if_true, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · have h := hnorm (Γ planeE v) (by simpa using twoLine_raise_weight Γ ((-2 : ℤ) : ℂ) v hv)
      rw [hr, map_zero, he] at h
      apply cancel _ _ h.symm
      apply div_ne_zero _ (by norm_num)
      norm_num
      intro e
      apply hu₁
      linear_combination e
    · simpa [hAv] using (hnorm v hv).symm
    · have h := hnorm (Γ planeF v) (by simpa using twoLine_lower_weight Γ ((2 : ℤ) : ℂ) v hv)
      rw [hf, map_zero, hl] at h
      apply cancel _ _ h.symm
      apply div_ne_zero _ (by norm_num)
      norm_num
      intro e
      apply hu₁
      linear_combination e
  · simp only [one_ne_zero, if_false, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · have hvE : Γ planeH (Γ planeE v) = (1 : ℂ) • Γ planeE v := by
        have h := twoLine_raise_weight Γ ((-1 : ℤ) : ℂ) v hv
        rwa [show ((-1 : ℤ) : ℂ) + 2 = 1 by norm_num] at h
      have h := hnorm (Γ planeE v) (by simpa using hvE)
      rw [hr, map_zero, he] at h
      apply cancel _ _ h.symm
      apply div_ne_zero _ (by norm_num)
      simpa using hu
    · simpa [hAv] using (hnorm v hv).symm

/-- If the exchange vanishes on the image of a compact constituent,
then inducing evaluation vanishes on that constituent. -/
theorem twoLine_wall_detected_constituent
    {U V W C : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup C] [Module ℂ C]
    (Γ : planeLie →ₗ⁅ℂ⁆ Module.End ℂ V) (Γ' : planeLie →ₗ⁅ℂ⁆ Module.End ℂ W)
    (ε : V →ₗ[ℂ] C) (ε' : W →ₗ[ℂ] C) (u : ℂ) (a : ℤ) (ha : a = 0 ∨ a = 1)
    (hu : u ≠ 0) (hu₁ : u ≠ 1)
    (hp : ∀ Y : planeLie, Y.val 1 0 = 0 → ε.comp (Γ Y) = ((u + 1) * Y.val 0 0) • ε)
    (A : V →ₗ[ℂ] W) (hA : ∀ Y v, A (Γ Y v) = Γ' Y (A v))
    (hnorm : ∀ v, Γ planeH v = (a : ℂ) • v → ε' (A v) = ε v)
    (H : Module.End ℂ U) (M : Submodule ℂ U) (F : U →ₗ[ℂ] V)
    (hF : (Γ planeH).comp F = F.comp H)
    (hpres : ∀ x ∈ M, A (F x) = 0)
    (hdec : M ≤ ⨆ q : ↥(if a = 0 then ({-2, 0, 2} : Set ℤ) else {-1, 1}),
      M ⊓ H.eigenspace (q.val : ℂ)) :
    M ≤ (ε.comp F).ker := by
  apply hdec.trans
  apply iSup_le
  intro q x hx
  have hx' := Module.End.mem_eigenspace_iff.mp hx.2
  have hf : Γ planeH (F x) = (q.val : ℂ) • F x := by
    have h := LinearMap.congr_fun hF x
    change Γ planeH (F x) = F (H x) at h
    rw [h, hx', map_smul]
  exact twoLine_wall_kernel_evaluation Γ Γ' ε ε' u a ha hu hu₁ hp A hA hnorm
    q.val q.property (F x) hf (hpres x hx.1)

section NormalizedInduction

open scoped TensorProduct

variable {B A l g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : OrdinaryInduction.NormalizedData P L)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations L)

local notation "V" => (N.parameterFunctor χ hP).obj Z
local notation "ev" => N.parameterEvaluation hP χ Z
local notation "p" => N.parabolicData.parabolic

/-- It suffices to compute the action of the triangular rank-one
subalgebra on the inducing fibre of the actual relative standard module.
The projection may have a nonzero split Cartan component, provided that
this component acts by zero on the inducing coefficient. -/
theorem twoLine_normalizedEvaluation_of_parabolic
    (j : planeLie →ₗ⁅ℂ⁆ g) (u : ℂ)
    (hflag : ∀ Y : planeLie, Y.val 1 0 = 0 → j Y ∈ p)
    (hZ : ∀ (Y : planeLie) (hY : Y.val 1 0 = 0) z,
      Z.action (N.parabolicData.projection ⟨j Y, hflag Y hY⟩) z = 0)
    (hd : ∀ (Y : planeLie) (hY : Y.val 1 0 = 0),
      N.halfDensity.differential ⟨j Y, hflag Y hY⟩ + χ.differential ⟨j Y, hflag Y hY⟩ =
        (u + 1) * Y.val 0 0) :
    ∀ (Y : planeLie), Y.val 1 0 = 0 →
      (ev).comp (((V).action.comp j) Y) = ((u + 1) * Y.val 0 0) • ev := by
  intro Y hY
  apply LinearMap.ext
  intro v
  change ev ((V).action (j Y) v) = ((u + 1) * Y.val 0 0) • ev v
  have he := N.parameterEvaluation_action hP χ Z (⟨j Y, hflag Y hY⟩ : p) v
  rw [hZ Y hY, zero_add, hd Y hY] at he
  exact he

end NormalizedInduction
end ClassicalFPP.SectionFour
