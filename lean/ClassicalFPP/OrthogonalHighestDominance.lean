import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicSl2
import Mathlib.GroupTheory.Perm.Cycle.Type

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Matrix Langlands.RealCoveringGroups

namespace ClassicalFPP

attribute [local instance] LieRing.ofAssociativeRing

section Paired

variable {J V : Type*} [Fintype J] [DecidableEq J]
  (opp : J → J) (ho : Function.Involutive opp)

local notation "𝔤" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)

variable [AddCommGroup V] [Module ℂ V] [finite : Module.Finite ℂ V]

include ho finite

/-- The real part of a primitive long-root weight is nonnegative. -/
theorem orthogonal_long_highestWeight_re (A : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (i j : J) (hij : i ≠ j)
    (hi : opp i ≠ i) (hj : opp j ≠ j) (hij' : opp i ≠ j)
    (v : V) (hv : v ≠ 0) (m n : ℂ)
    (hm : A (orthogonalPairingRootVector opp ho i i) v = m • v) (hn : A (orthogonalPairingRootVector opp ho j j) v = n • v)
    (he : A (orthogonalPairingRootVector opp ho i j) v = 0) : n.re ≤ m.re := by
  have ht := isSl2Triple_orthogonalPairing_long opp ho i j hij hi hj hij'
  letI : LieRingModule 𝔤 V := LieRingModule.compLieHom V A
  letI : LieModule ℂ 𝔤 V := LieModule.compLieHom V A
  have hp : ht.HasPrimitiveVectorWith v (m - n) := by
    refine ⟨hv, ?_, he⟩
    change A ((orthogonalPairingRootVector opp ho i i) - (orthogonalPairingRootVector opp ho j j)) v = (m - n) • v
    rw [map_sub, LinearMap.sub_apply, hm, hn, sub_smul]
  obtain ⟨q, hq⟩ := hp.exists_nat
  have hr := congrArg Complex.re hq
  simp only [Complex.sub_re, Complex.natCast_re] at hr
  linarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q]

theorem orthogonal_short_highestWeight_re (A : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (i j : J)
    (hi : opp i ≠ i) (hj : opp j = j) (hij : i ≠ j)
    (v : V) (hv : v ≠ 0) (m : ℂ)
    (hm : A (orthogonalPairingRootVector opp ho i i) v = m • v) (he : A (orthogonalPairingRootVector opp ho i j) v = 0) : 0 ≤ m.re := by
  have ht := isSl2Triple_orthogonalPairing_short opp ho i j hi hj hij
  letI : LieRingModule 𝔤 V := LieRingModule.compLieHom V A
  letI : LieModule ℂ 𝔤 V := LieModule.compLieHom V A
  have hp : ht.HasPrimitiveVectorWith v (2 * m) := by
    refine ⟨hv, ?_, he⟩
    change A (2 • (orthogonalPairingRootVector opp ho i i)) v = (2 * m) • v
    rw [two_nsmul, map_add, LinearMap.add_apply, hm, ← add_smul, two_mul]
  obtain ⟨q, hq⟩ := hp.exists_nat
  have hr := congrArg Complex.re hq
  norm_num at hr
  linarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q]

variable {r : ℕ} (p : Fin r ↪ J) (h : J → ℝ)
  (hneg : ∀ j, h (opp j) = -h j) (hpos : ∀ i, 0 < h (p i))
  (hanti : StrictAnti (h ∘ p))

include hneg hpos

omit ho finite in
private theorem positive_not_fixed (i : Fin r) : opp (p i) ≠ p i := by
  intro he
  have hn := hneg (p i)
  rw [he] at hn
  linarith [hpos i]

omit ho finite in
private theorem positive_ne_opposite (i j : Fin r) : p i ≠ opp (p j) := by
  intro he
  have hn := hneg (p j)
  rw [← he] at hn
  linarith [hpos i, hpos j]

include hanti in
/-- A paired highest vector satisfies both long-root dominance inequalities, without assuming integrality. -/
theorem paired_highestWeight_re_dominant (A : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (w : Fin r → ℂ) (v : V) (hv : v ≠ 0)
    (hw : ∀ i, A (orthogonalPairingRootVector opp ho (p i) (p i)) v = w i • v)
    (hkill : ∀ x y, h y < h x → A (orthogonalPairingRootVector opp ho x y) v = 0)
    (i j : Fin r) (hij : i < j) : (w j).re ≤ (w i).re ∧ -(w j).re ≤ (w i).re := by
  have hpi := positive_not_fixed opp p h hneg hpos i
  have hpj := positive_not_fixed opp p h hneg hpos j
  have hpij : p i ≠ p j := p.injective.ne (ne_of_lt hij)
  have hoij : opp (p i) ≠ p j := (positive_ne_opposite opp p h hneg hpos j i).symm
  have h₁ := orthogonal_long_highestWeight_re opp ho A (p i) (p j) hpij hpi hpj hoij
    v hv (w i) (w j) (hw i) (hw j) (hkill _ _ (hanti hij))
  have hn : A (orthogonalPairingRootVector opp ho (opp (p j)) (opp (p j))) v = (-w j) • v := by
    rw [orthogonalPairingRootVector_opposite_diagonal, map_neg, LinearMap.neg_apply, hw, neg_smul]
  have h₂ := orthogonal_long_highestWeight_re opp ho A (p i) (opp (p j))
    (positive_ne_opposite opp p h hneg hpos i j) hpi
    (by rw [ho (p j)]; exact Ne.symm hpj) (ho.injective.ne hpij)
    v hv (w i) (-w j) (hw i) hn (hkill _ _ (by rw [hneg]; linarith [hpos i, hpos j]))
  exact ⟨h₁, by simpa only [Complex.neg_re] using h₂⟩

/-- A fixed coordinate supplies the short-root inequalities of type B. -/
theorem paired_highestWeight_re_nonneg_of_fixed (A : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (z : J) (hz : opp z = z)
    (w : Fin r → ℂ) (v : V) (hv : v ≠ 0)
    (hw : ∀ i, A (orthogonalPairingRootVector opp ho (p i) (p i)) v = w i • v)
    (hkill : ∀ x y, h y < h x → A (orthogonalPairingRootVector opp ho x y) v = 0) (i : Fin r) : 0 ≤ (w i).re := by
  have hz₀ : h z = 0 := by have hn := hneg z; rw [hz] at hn; linarith
  have hiz : p i ≠ z := by intro he; have hi := hpos i; rw [he, hz₀] at hi; linarith
  exact orthogonal_short_highestWeight_re opp ho A (p i) z
    (positive_not_fixed opp p h hneg hpos i) hz hiz v hv (w i) (hw i)
    (hkill _ _ (by rw [hz₀]; exact hpos i))

end Paired

theorem involution_exists_fixed_of_odd_card {J : Type*} [Fintype J]
    (opp : J → J) (ho : Function.Involutive opp) (hodd : Odd (Fintype.card J)) :
    ∃ z, opp z = z := by
  classical
  let σ : Equiv.Perm J := ⟨opp, opp, ho, ho⟩
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hnot : ¬2 ∣ Fintype.card J := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hodd
  have hs : σ ^ (2 : ℕ) ^ (1 : ℕ) = 1 := by
    simp only [pow_one, pow_two]
    ext x
    exact ho x
  exact Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) hnot hs

end ClassicalFPP
