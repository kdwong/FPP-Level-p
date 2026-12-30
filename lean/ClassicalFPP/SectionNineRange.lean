import ClassicalFPP.SectionNineSeparation
import ClassicalFPP.SectionThreeTypeARange

/-! The two parabolics in the separation argument and the outer good range. -/
noncomputable section
open Module LieAlgebra LieModule
open scoped BigOperators Classical TensorProduct
namespace ClassicalFPP.SectionNine

universe u v
variable {A₀ B B' : Type u} {g₀ : Type v} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B] [CommRing B'] [HopfAlgebra ℂ B']
  {P : CartanPair A₀ g₀} {ι κ : Type*} {Λ a z : ι → ℝ} {D : SpectralData Λ a κ}

local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- The Cartan and all root spaces of nonnegative degree. -/
def nonnegative (C : PositiveCartan 𝔤) (H : C.h) : Submodule ℂ 𝔤 :=
  C.h.toSubmodule ⊔ ⨆ α : C.h.root, ⨆ (_ : 0 ≤ (α.1 H).re),
    (rootSpace C.h (α.1 : C.h → ℂ)).toSubmodule

omit [IsSemisimple ℝ g₀] in
theorem nonnegative_mono (C : PositiveCartan 𝔤) (H H' : C.h)
    (h : ∀ α : C.h.root, 0 ≤ (α.1 H).re → 0 ≤ (α.1 H').re) :
    nonnegative C H ≤ nonnegative C H' := by
  refine sup_le_sup le_rfl (iSup_mono fun α ↦ iSup_le fun ha ↦ ?_)
  exact le_iSup_of_le (h α ha) le_rfl

theorem space_eq (Q : ProperThetaStableParabolic P B) :
    Q.q.toSubmodule = nonnegative Q.C Q.grading := Q.parabolic_space

namespace SpectralData.Outer

theorem parabolic_le (h : D.Outer z)
    (Q₁ : ProperThetaStableParabolic P B') (Q : ProperThetaStableParabolic P B)
    (hC : Q₁.C = Q.C) (e : ι → Module.Dual ℂ Q.C.h) (t₁ t : ℝ)
    (ha : ∀ i, (e i (hC ▸ Q₁.grading)).re = a i + t₁)
    (hz : ∀ i, (e i Q.grading).re = z i + t)
    (hroot : ∀ β, ∃ i j, i ≠ j ∧ Q.C.rootSystem.root β = e i - e j) :
    Q₁.q ≤ Q.q := by
  let H : Q.C.h := hC ▸ Q₁.grading
  have he : nonnegative Q₁.C Q₁.grading = nonnegative Q.C H := by
    exact (show ∀ (C : PositiveCartan 𝔤) (h' : Q₁.C = C),
      nonnegative Q₁.C Q₁.grading = nonnegative C (h' ▸ Q₁.grading) from
      fun _ h' ↦ by subst h'; rfl) _ hC
  change Q₁.q.toSubmodule ≤ Q.q.toSubmodule
  rw [space_eq, space_eq, he]
  apply nonnegative_mono
  intro β hβ
  obtain ⟨i,j,_,hr⟩ := hroot β
  change 0 ≤ (Q.C.rootSystem.root β H).re at hβ
  change 0 ≤ (Q.C.rootSystem.root β Q.grading).re
  rw [hr, LinearMap.sub_apply, Complex.sub_re, ha, ha] at hβ
  rw [hr, LinearMap.sub_apply, Complex.sub_re, hz, hz]
  exact sub_nonneg.mpr (by linarith [h.contains i j (by linarith)])

theorem good_range [Fintype ι] (h : D.Outer z)
    (Q : ProperThetaStableParabolic P B) (param : Module.Dual ℂ Q.C.h)
    (form : Q.C.rootSystem.InvariantForm)
    (e : ι → Module.Dual ℂ Q.C.h) (c d : ℂ) (hc : c ≠ 0)
    (he : ∀ i j, form.form (e i) (e j) = (if i = j then c else 0) + d)
    (t : ℝ) (hz : ∀ i, (e i Q.grading).re = z i + t)
    (hroot : ∀ β, ∃ i j, i ≠ j ∧ Q.C.rootSystem.root β = e i - e j)
    (lam : ι → ℂ) (hlam : ∀ i, (lam i).re = Λ i)
    (hparam : param + Q.rhoU = ∑ k, lam k • e k) :
    ∀ β, 0 < Q.shiftedPairing param β := by
  intro β
  obtain ⟨i,j,hij,hr⟩ := hroot β.val
  have hβ := β.property
  change 0 < (Q.C.rootSystem.root β.val Q.grading).re at hβ
  rw [hr, LinearMap.sub_apply, Complex.sub_re, hz, hz] at hβ
  change 0 < (Q.C.rootSystem.coroot' β.val (param + Q.rhoU)).re
  rw [SectionThree.typeA_coroot_pairing_of_difference Q.C.rootSystem form e c d hc he
    β.val i j hij hr lam _ hparam, Complex.sub_re, hlam, hlam]
  exact sub_pos.mpr (h.positive i j (by linarith))

end SpectralData.Outer
end ClassicalFPP.SectionNine
