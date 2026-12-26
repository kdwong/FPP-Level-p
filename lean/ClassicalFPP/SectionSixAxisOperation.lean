import ClassicalFPP.SectionSixExterior
import ClassicalFPP.SectionSixHodge

/-! Insertion and contraction on an arbitrary ordered exterior basis. -/

noncomputable section
open Module ClassicalFPP.LieCochain
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
variable {I W : Type*} [LinearOrder I] [Fintype I] [AddCommGroup W] [Module ℂ W]
  (b : Basis I ℂ W) (i : I) {n : ℕ}

/-- Contraction is zero on scalars. -/
def removeAxis (b : Basis I ℂ W) (i : I) : (n : ℕ) → (⋀[ℂ]^n W) →ₗ[ℂ] ⋀[ℂ]^(n - 1) W
  | 0 => 0
  | n + 1 => exteriorContraction (b.coord i) n

theorem insert_basis_eq_zero_iff (S : Set.powersetCard I n) :
    exteriorInsertion (b i) n (b.exteriorPower n S) = 0 ↔ i ∈ S.val := by
  let e := Set.powersetCard.ofFinEmbEquiv.symm S
  have hi : Finset.univ.image e = S.val := by
    simpa only [e, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
      Finset.image_orderEmbOfFin_univ S.val S.prop
  have hb : b.exteriorPower n S = exteriorPower.ιMulti ℂ n (fun j ↦ b (e j)) := by
    rw [exteriorPower.basis_apply]
    rfl
  rw [hb, ← hi]
  constructor
  · intro h
    by_contra hn
    exact exterior_insertion_ne_zero b e e.injective i
      (fun j hij ↦ hn (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hij.symm⟩)) h
  intro hi
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
  exact exterior_insertion_eq_zero b e i ⟨j, hj⟩

theorem remove_basis_ne_zero_iff (S : Set.powersetCard I n) :
    removeAxis b i n (b.exteriorPower n S) ≠ 0 ↔ i ∈ S.val := by
  cases n with
  | zero =>
    have hh : S.val = ∅ := Finset.card_eq_zero.mp S.prop
    simp [removeAxis, hh]
  | succ n =>
    constructor
    · intro hn
      by_contra hi
      let e := Set.powersetCard.ofFinEmbEquiv.symm S
      have he : Finset.univ.image e = S.val := by
        simpa only [e, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
          Finset.image_orderEmbOfFin_univ S.val S.prop
      rw [← he] at hi
      apply hn
      have hz := exterior_contraction_eq_zero b e i
        (fun j hij ↦ hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hij.symm⟩))
      simpa only [removeAxis, exteriorPower.basis_apply,
        exteriorPower.ιMulti_family, e] using! hz
    intro hi hz
    have h := exteriorContraction_insertion (b.coord i) (b i) (b.exteriorPower (n + 1) S)
    change exteriorContraction (b.coord i) n (b.exteriorPower (n + 1) S) = 0 at hz
    rw [(insert_basis_eq_zero_iff b i S).mpr hi, hz, map_zero, map_zero, sub_zero,
      show b.coord i (b i) = 1 by simp [Basis.coord_apply], one_smul] at h
    exact (b.exteriorPower (n + 1)).ne_zero S h.symm

end ClassicalFPP.SectionSix
