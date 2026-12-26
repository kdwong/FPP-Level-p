import ClassicalFPP.SectionFourRankOneNormalized
import ClassicalFPP.SectionFourRankOneOrdinaryCompactBasis
import ClassicalFPP.SectionFourSignAlgebraicRankOne

/-! The normalized operator in the original compact realization of the
rank-one algebraic principal series. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RankOne

open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "V" => (ℤ →₀ ℂ)
local notation "b" => rankOneCompactWeightVector

section
variable {S T : Type} [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    (a : ℤ) (z : ℂ) (e : V ≃ₗ[ℂ] S) (f : V ≃ₗ[ℂ] T)

def transported : S →ₗ[ℂ] T :=
  f.toLinearMap.comp ((operator a z).comp e.symm.toLinearMap)

@[simp] theorem transported_apply (v : V) :
    transported a z e f (e v) = f (operator a z v) := by
  simp [transported]

private theorem transport_step (X : Module.End ℂ S) (Y : Module.End ℂ T)
    (E F : Module.End ℂ V)
    (hx : X.comp e.toLinearMap = e.toLinearMap.comp E)
    (hy : Y.comp f.toLinearMap = f.toLinearMap.comp F)
    (h : (operator a z).comp E = F.comp (operator a z)) (v : S) :
    transported a z e f (X v) = Y (transported a z e f v) := by
  obtain ⟨w, rfl⟩ := e.surjective v
  rw [show X (e w) = e (E w) from LinearMap.congr_fun hx w, transported_apply,
    transported_apply, show operator a z (E w) = F (operator a z w) from LinearMap.congr_fun h w]
  exact (LinearMap.congr_fun hy (operator a z w)).symm

theorem transported_lie (ha : 0 ≤ a ∧ a ≤ 1) (hz : 0 ≤ z.re)
    (Γ : planeLie →ₗ⁅ℂ⁆ Module.End ℂ S) (Γ' : planeLie →ₗ⁅ℂ⁆ Module.End ℂ T)
    (ε : S →ₗ[ℂ] ℂ) (ε' : T →ₗ[ℂ] ℂ)
    (he : ∀ r, ε (e (b r)) = 1) (hf : ∀ r, ε' (f (b r)) = 1)
    (hh : (Γ planeH).comp e.toLinearMap = e.toLinearMap.comp (rankOneCompactCartan a))
    (hh' : (Γ' planeH).comp f.toLinearMap = f.toLinearMap.comp (rankOneCompactCartan a))
    (hp : ∀ X : planeLie, X.val 1 0 = 0 → ε.comp (Γ X) = ((z + 1) * X.val 0 0) • ε)
    (hp' : ∀ X : planeLie, X.val 1 0 = 0 → ε'.comp (Γ' X) = ((-z + 1) * X.val 0 0) • ε')
    (X : planeLie) (v : S) :
    transported a z e f (Γ X v) = Γ' X (transported a z e f v) := by
  obtain ⟨he₁, hf₁⟩ := rankOneCompact_actions_of_upper_triangular_evaluation a z e Γ ε he hh hp
  obtain ⟨he₂, hf₂⟩ := rankOneCompact_actions_of_upper_triangular_evaluation a (-z) f Γ' ε' hf hh' hp'
  obtain ⟨hE, hF, hH⟩ := intertwines a ha hz
  have E := transport_step a z e f _ _ _ _ he₁ he₂ hE v
  have F := transport_step a z e f _ _ _ _ hf₁ hf₂ hF v
  have H := transport_step a z e f _ _ _ _ hh hh' hH v
  have hm : X ∈ plane_sl2.toLieSubalgebra ℂ := by rw [plane_sl2_spans]; trivial
  obtain ⟨u, w, t, hX⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hm
  rw [plane_sl2.lie_e_f] at hX
  subst X
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, E, F, H]

local notation "A₀" => compactSymplecticCoordinateAlgebra 1
local notation "A" => ℂ ⊗[ℝ] A₀

private theorem basis_coaction (c : RationalRepresentation A₀ S)
    (he : (rankOneNativeCompactCartan c).comp e.toLinearMap =
      e.toLinearMap.comp (rankOneCompactCartan a)) (r : ℤ) :
    c.coact (e (b r)) = (e (b r)) ⊗ₜ[ℂ] (((rankOneNativeCharacter) ^ (a + 2*r) : GroupLike ℂ A) : A) := by
  apply (rankOneNativeCompactCartan_eigenspace_iff c _ _).mp
  apply Module.End.mem_eigenspace_iff.mpr
  have h := LinearMap.congr_fun he (b r)
  change rankOneNativeCompactCartan c (e (b r)) = e (rankOneCompactCartan a (b r)) at h
  simpa only [rankOneCompactCartan_weightVector, map_smul] using h

theorem transported_compact (c : RationalRepresentation A₀ S) (d : RationalRepresentation A₀ T)
    (he : (rankOneNativeCompactCartan c).comp e.toLinearMap =
      e.toLinearMap.comp (rankOneCompactCartan a))
    (hf : (rankOneNativeCompactCartan d).comp f.toLinearMap =
      f.toLinearMap.comp (rankOneCompactCartan a)) :
    d.coact.comp (transported a z e f) = ((transported a z e f).rTensor A).comp c.coact := by
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := e.surjective v
  suffices h : (d.coact.comp (transported a z e f)).comp e.toLinearMap =
      (((transported a z e f).rTensor A).comp c.coact).comp e.toLinearMap from LinearMap.congr_fun h x
  apply Finsupp.lhom_ext'
  intro r
  apply LinearMap.ext_ring
  change d.coact (transported a z e f (e (b r))) =
    (transported a z e f).rTensor A (c.coact (e (b r)))
  rw [basis_coaction a e c he, LinearMap.rTensor_tmul, transported_apply, operator_apply,
    map_smul, map_smul, basis_coaction a f d hf, TensorProduct.smul_tmul']

end

end ClassicalFPP.SectionFour.RankOne

