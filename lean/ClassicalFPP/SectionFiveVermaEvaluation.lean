import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveVermaCentralCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OneSidedHarishChandraProjection

/-! Highest coefficients and Harish--Chandra evaluation on actual Verma quotients. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

set_option maxHeartbeats 1500000 in
theorem exists_verma_highest_coefficient
    (h b : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (hb : h ≤ b) (H : h)
    (hc : IsCompl (positiveRootSubalgebra h (-H)).toSubmodule b.toSubmodule)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (χ : Module.Dual ℂ h)
    (hd : ∀ Y : h, d (h.inclusion hb Y) 1 = χ Y) :
    let M := compactLieInducedModule b d
    ∃ l : M →ₗ[ℂ] ℂ, l (compactLieInducedGenerator b d 1) = 1 ∧
      (∀ (Y : h) (v : M), l (ι (Y : g) • v) = χ Y • l v) ∧
      ∀ (X : positiveRootSubalgebra h (-H)) (v : M), l (ι (X : g) • v) = 0 := by
  classical
  intro M
  let v : M := compactLieInducedGenerator b d 1
  let A : U →ₐ[ℂ] Module.End ℂ M := Algebra.lsmul ℂ ℂ M
  obtain ⟨r, bp, α, hneg, hα⟩ := exists_negativeRootSubalgebra_weight_basis h H
  let bb := Module.finBasis ℂ b
  obtain ⟨B, hB, hB₀, hw⟩ :=
    exists_weight_basis_of_lie_induction_from_character h b hb d χ hd _ hc bp bb α hα
  let l := B.coord 0
  have hcartan (Y : h) (x : M) : l (ι (Y : g) • x) = χ Y • l x := by
    have he : l.comp (A (ι (Y : g))) = χ Y • l := by
      apply B.ext
      intro a
      change l (ι (Y : g) • B a) = χ Y • l (B a)
      rw [hw a Y, map_smul]
      by_cases ha : a = 0
      · subst a; simp [l]
      · have hla : l (B a) = 0 := by
          change B.repr (B a) 0 = 0
          rw [B.repr_self, Finsupp.single_eq_of_ne' ha]
        rw [hla, smul_zero, smul_zero]
    exact LinearMap.congr_fun he x
  have hzero (x : M) (c : ℂ) (hx : ι (H : g) • x = c • x) (hlt : c.re < (χ H).re) :
      l x = 0 := by
    have he := hcartan H x
    rw [hx, map_smul] at he
    by_contra hn
    have heq : c = χ H := mul_right_cancel₀ hn (by simpa only [smul_eq_mul] using he)
    exact (ne_of_lt hlt) (congrArg Complex.re heq)
  have hsum (xs : List (Fin r)) : ((xs.map fun i ↦ α i H).sum).re ≤ 0 := by
    induction xs with
    | nil => simp
    | cons i xs ih => simpa using add_nonpos (hneg i).le ih
  have hnegBasis (i : Fin r) : l.comp (A (ι (bp i : g))) = 0 := by
    apply B.ext
    intro a
    change l (ι (bp i : g) • B a) = 0
    rw [hB a]
    let xs := a.toMultiset.sort (· ≤ ·)
    have hv : ι (H : g) • v = χ H • v := by simpa [v, hB₀] using hw 0 H
    have he := enveloping_word_smul_eigenvalue (H : g) (fun j ↦ (bp j : g)) v
      (χ H) (fun j ↦ α j H) hv (fun j ↦ hα j H) (i :: xs)
    have hlt : (χ H + ((i :: xs).map fun j ↦ α j H).sum).re < (χ H).re := by
      simp only [List.map_cons, List.sum_cons, Complex.add_re]
      linarith [hneg i, hsum xs]
    change l (ι (bp i : g) • (pbwMonomial ℂ g (fun j ↦ (bp j : g)) xs • v)) = 0
    apply hzero _ _ ?_ hlt
    simpa only [pbwMonomial_cons, mul_smul] using he
  refine ⟨l, ?_, hcartan, ?_⟩
  · rw [← hB₀]
    change B.repr (B 0) 0 = 1
    rw [B.repr_self, Finsupp.single_eq_same]
  · intro X x
    let F : positiveRootSubalgebra h (-H) →ₗ[ℂ] ℂ := l.comp
      ((A.toLinearMap.flip x).comp ((ι).toLinearMap.comp
        (positiveRootSubalgebra h (-H)).incl.toLinearMap))
    have hF : F = 0 := by
      apply bp.ext
      intro i
      exact LinearMap.congr_fun (hnegBasis i) x
    exact LinearMap.congr_fun hF X

private theorem verma_module_center_scalar
    (h b : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (hb : h ≤ b) (H : h)
    (hc : IsCompl (positiveRootSubalgebra h (-H)).toSubmodule b.toSubmodule)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (χ : Module.Dual ℂ h)
    (hd : ∀ Y : h, d (h.inclusion hb Y) 1 = χ Y) (z : Subalgebra.center ℂ U) :
    ∃ c : ℂ, ∀ x : compactLieInducedModule b d, (z : U) • x = c • x := by
  let Q : Submodule U (compactLieInducedModule b d) := ⊥
  obtain ⟨c, hc⟩ := verma_quotient_center_scalar h b hb H hc d χ hd Q z
  refine ⟨c, fun x ↦ ?_⟩
  apply (Q.quotEquivOfEqBot rfl).symm.injective
  change Q.mkQ ((z : U) • x) = Q.mkQ (c • x)
  rw [Q.mkQ.map_smul]
  exact (hc (Q.mkQ x)).trans ((Q.mkQ.restrictScalars ℂ).map_smul c x).symm

set_option maxHeartbeats 1500000 in
theorem verma_quotient_center_evaluation
    (h b : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (hb : h ≤ b) (H : h)
    (hc : IsCompl (positiveRootSubalgebra h (-H)).toSubmodule b.toSubmodule)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (χ : h →ₗ⁅ℂ⁆ ℂ)
    (hd : ∀ Y : h, d (h.inclusion hb Y) 1 = χ Y)
    (pHC : Subalgebra.center ℂ U →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ h)
    (hpHC : ∀ z : Subalgebra.center ℂ U,
      z.val - UniversalEnvelopingAlgebra.lift ℂ ((ι).comp h.incl) (pHC z) ∈
        Submodule.span ℂ {a : U | ∃ (X : positiveRootSubalgebra h (-H)) (u : U), a = ι (X : g) * u})
    (N : Submodule U (compactLieInducedModule b d)) :
    ∀ (z : Subalgebra.center ℂ U) (x : compactLieInducedModule b d ⧸ N),
      (z : U) • x = UniversalEnvelopingAlgebra.lift ℂ χ (pHC z) • x := by
  let M := compactLieInducedModule b d
  let A : U →ₐ[ℂ] Module.End ℂ M := Algebra.lsmul ℂ ℂ M
  let D := A.toLieHom.comp ι
  have hA : UniversalEnvelopingAlgebra.lift ℂ D = A :=
    ((UniversalEnvelopingAlgebra.lift_unique ℂ D A).mp rfl).symm
  obtain ⟨l, hl, hcartan, hnegative⟩ := exists_verma_highest_coefficient h b hb H hc d χ.toLinearMap hd
  intro z x
  obtain ⟨c, hz⟩ := verma_module_center_scalar h b hb H hc d χ.toLinearMap hd z
  have he := enveloping_evaluation_of_positive_congruence h (positiveRootSubalgebra h (-H))
    D l χ hnegative hcartan z.val (pHC z) (hpHC z)
      (compactLieInducedGenerator b d 1)
  rw [hA] at he
  change l (z.val • compactLieInducedGenerator b d 1) = _ at he
  rw [hz, map_smul, hl] at he
  have hce : c = UniversalEnvelopingAlgebra.lift ℂ χ (pHC z) := by
    simpa only [smul_eq_mul, mul_one] using he
  obtain ⟨y, rfl⟩ := N.mkQ_surjective x
  calc
    z.val • N.mkQ y = N.mkQ (z.val • y) := (N.mkQ.map_smul _ _).symm
    _ = N.mkQ (c • y) := congrArg N.mkQ (hz y)
    _ = c • N.mkQ y := (N.mkQ.restrictScalars ℂ).map_smul _ _
    _ = _ := by rw [hce]

end ClassicalFPP.SectionFive
