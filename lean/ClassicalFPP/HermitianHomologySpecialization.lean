import ClassicalFPP.PolynomialCycleRank
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

open CategoryTheory Polynomial Matrix

namespace ClassicalFPP

variable (S : ShortComplex (ModuleCat ℂ))

local notation "Z" => LinearMap.ker S.g.hom
local notation "B" => LinearMap.range S.moduleCatToCycles

/-- The class in homology of a vector in the kernel of the outgoing differential. -/
def moduleCycleClass : Z →ₗ[ℂ] S.homology :=
  S.moduleCatHomologyIso.inv.hom.comp (B).mkQ

theorem moduleCycleClass_surjective : Function.Surjective (moduleCycleClass S) := by
  intro y
  let e := S.moduleCatHomologyIso
  obtain ⟨z, hz⟩ := (B).mkQ_surjective (e.hom y)
  refine ⟨z, ?_⟩
  change e.inv ((B).mkQ z) = y
  rw [hz]
  have he := congr($(e.hom_inv_id) y)
  simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using he

variable (b : S.X₂ →ₗ⋆[ℂ] S.X₂ →ₗ[ℂ] ℂ) (hb : b.IsSymm)
  (e : S.X₁ →ₗ⋆[ℂ] S.X₃ →ₗ[ℂ] ℂ)
  (h : ∀ x z, b (S.f x) z = e x (S.g z))

include h in
private theorem boundary_le_ker_cycleForm : B ≤ (b.domRestrict₁₂ Z Z).ker := by
  rintro z ⟨a, rfl⟩
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro w
  change b (S.f a) w.val = 0
  rw [h, show S.g w.val = 0 from w.property, map_zero]

private def quotientCycleForm : (Z ⧸ B) →ₗ⋆[ℂ] (Z ⧸ B) →ₗ[ℂ] ℂ :=
  LinearMap.IsRefl.liftQ₂ (b.domRestrict₁₂ Z Z) B (hb.domRestrict Z).isRefl
    (boundary_le_ker_cycleForm S b e h)

private def homologyToQuotient : S.homology →ₗ[ℂ] (Z ⧸ B) :=
  S.moduleCatHomologyIso.hom.hom

/-- A Hermitian form for which the incoming differential is adjoint to the outgoing
differential against a cross pairing descends to homology. -/
def homologyHermitianForm : S.homology →ₗ⋆[ℂ] S.homology →ₗ[ℂ] ℂ :=
  ((quotientCycleForm S b hb e h).comp (homologyToQuotient S)).compl₂ (homologyToQuotient S)

private theorem homologyToQuotient_cycleClass (x : Z) :
    homologyToQuotient S (moduleCycleClass S x) = (B).mkQ x := by
  let iso := S.moduleCatHomologyIso
  have hx := congr($(iso.inv_hom_id).hom ((B).mkQ x))
  exact hx

@[simp] theorem homologyHermitianForm_apply_class (z w : Z) :
    homologyHermitianForm S b hb e h (moduleCycleClass S z) (moduleCycleClass S w) = b z.val w.val := by
  change quotientCycleForm S b hb e h
    (homologyToQuotient S (moduleCycleClass S z)) (homologyToQuotient S (moduleCycleClass S w)) = _
  rw [homologyToQuotient_cycleClass, homologyToQuotient_cycleClass]
  rfl

theorem homologyHermitianForm_isSymm : (homologyHermitianForm S b hb e h).IsSymm := by
  constructor
  intro x y
  obtain ⟨z, rfl⟩ := moduleCycleClass_surjective S x
  obtain ⟨w, rfl⟩ := moduleCycleClass_surjective S y
  simpa only [homologyHermitianForm_apply_class] using hb.eq z.val w.val

private theorem moduleCycleClass_eq_zero_iff (z : Z) :
    moduleCycleClass S z = 0 ↔ z ∈ B := by
  have hq : (B).mkQ z = 0 ↔ z ∈ B := Submodule.Quotient.mk_eq_zero B
  constructor
  · intro hz
    apply hq.mp
    rw [← homologyToQuotient_cycleClass S z, hz, map_zero]
  · intro hz
    let q : (Z ⧸ B) →ₗ[ℂ] S.homology := S.moduleCatHomologyIso.inv.hom
    change q ((B).mkQ z) = 0
    rw [hq.mpr hz, map_zero]

/-- Nondegeneracy of the descended form is equivalent to the boundaries
being the entire radical of the restriction to cycles. -/
theorem homologyHermitianForm_nondegenerate_iff :
    (homologyHermitianForm S b hb e h).Nondegenerate ↔ (b.domRestrict₁₂ Z Z).ker = B := by
  let H := homologyHermitianForm S b hb e h
  constructor
  · intro hH
    apply le_antisymm _ (boundary_le_ker_cycleForm S b e h)
    intro z hz
    apply (moduleCycleClass_eq_zero_iff S z).mp
    apply hH.1
    intro y
    obtain ⟨w, rfl⟩ := moduleCycleClass_surjective S y
    rw [homologyHermitianForm_apply_class]
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hz) w
  · intro hker
    have hl : H.SeparatingLeft := by
      intro x hx
      obtain ⟨z, rfl⟩ := moduleCycleClass_surjective S x
      apply (moduleCycleClass_eq_zero_iff S z).mpr
      rw [← hker]
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro w
      exact (homologyHermitianForm_apply_class S b hb e h z w).symm.trans
        (hx (moduleCycleClass S w))
    exact ⟨hl, fun x hx ↦ hl x fun y ↦
      (homologyHermitianForm_isSymm S b hb e h).isRefl.eq_iff.mpr (hx y)⟩

/-- A separating middle pairing and a perfect pairing from the incoming term to
the full dual of the outgoing term give a nondegenerate homology form. -/
theorem homologyHermitianForm_nondegenerate_of_perfect
    (hsep : b.SeparatingLeft) (hperf : Function.Surjective e) :
    (homologyHermitianForm S b hb e h).Nondegenerate := by
  apply (homologyHermitianForm_nondegenerate_iff S b hb e h).mpr
  apply le_antisymm _ (boundary_le_ker_cycleForm S b e h)
  intro z hz
  have hann : b z.val ∈ (Z).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hz) ⟨v, hv⟩
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hann
  obtain ⟨w, hw⟩ := hann
  obtain ⟨x, hx⟩ := hperf w
  have hzx : z.val = S.f x := by
    apply sub_eq_zero.mp
    apply hsep
    intro v
    have he := LinearMap.congr_fun hw v
    change w (S.g v) = b z.val v at he
    rw [map_sub, LinearMap.sub_apply, h, hx, he, sub_self]
  exact ⟨x, Subtype.ext hzx.symm⟩

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A nondegenerate homology form is positive definite if its special cycle values are
represented by a polynomial matrix pairing, with nonnegativity on cycles and no rank increase
at arbitrarily small positive parameters. -/
theorem homologyHermitianForm_positive_of_polynomial_cycles
    (M : Matrix m n ℝ[X]) (A : Matrix n n ℝ[X])
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧
      (M.map (evalRingHom t)).rank ≤ (M.map (evalRingHom 0)).rank ∧
      (∀ x : n → ℝ, M.map (evalRingHom t) *ᵥ x = 0 →
        0 ≤ x ⬝ᵥ (A.map (evalRingHom t) *ᵥ x)))
    (hcoord : ∀ z : Z, ∃ v : n → ℝ, M.map (evalRingHom 0) *ᵥ v = 0 ∧
      (b z.val z.val).re = v ⬝ᵥ (A.map (evalRingHom 0) *ᵥ v))
    (hnd : (homologyHermitianForm S b hb e h).Nondegenerate) :
    ∀ x : S.homology, x ≠ 0 → 0 < (homologyHermitianForm S b hb e h x x).re := by
  apply positive_of_nonnegative _ (homologyHermitianForm_isSymm S b hb e h) hnd
  intro x
  obtain ⟨z, rfl⟩ := moduleCycleClass_surjective S x
  obtain ⟨v, hv, he⟩ := hcoord z
  rw [homologyHermitianForm_apply_class, he]
  exact polynomial_cycle_pairing_nonnegative_of_rank_le M A hnear v hv

end ClassicalFPP

