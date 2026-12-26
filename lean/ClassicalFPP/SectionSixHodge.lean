import ClassicalFPP.SectionSixAxisExterior
import ClassicalFPP.ExteriorProductSign
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Module

/-! The actual middle-degree Hodge operator and the two complementary
axis-character tensors in Lemma 6.3. The volume is normalized on the ordered
coordinate basis. -/

noncomputable section
open scoped Classical BigOperators
open Set Set.powersetCard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}

def topColumn (hmid : Fintype.card I = 2 * n) : powersetCard I (n + n) :=
  ⟨Finset.univ, by change Finset.univ.card = n + n; simp [hmid, two_mul]⟩

def middleVolume (hmid : Fintype.card I = 2 * n) : Module.Dual ℂ (⋀[ℂ]^(n + n) (I → ℂ)) :=
  (axisExteriorBasis (n + n)).coord (topColumn hmid)

def middleHodgeCoefficient (hmid : Fintype.card I = 2 * n) (S : powersetCard I n) : ℂ :=
  middleVolume hmid (wedgeProduct (axisExteriorBasis n S)
    (axisExteriorBasis n (complementaryColumn S hmid)))

/-- Hodge duality for the standard complex bilinear form and ordered volume. -/
def middleHodge (hmid : Fintype.card I = 2 * n) : Module.End ℂ (⋀[ℂ]^n (I → ℂ)) :=
  (axisExteriorBasis n).constr ℂ (fun S ↦ middleHodgeCoefficient hmid S •
    axisExteriorBasis n (complementaryColumn S hmid))

theorem middleHodge_basis (hmid : Fintype.card I = 2 * n) (S : powersetCard I n) :
    middleHodge hmid (axisExteriorBasis n S) = middleHodgeCoefficient hmid S •
      axisExteriorBasis n (complementaryColumn S hmid) := by
  exact (axisExteriorBasis n).constr_basis ℂ _ S

theorem complementaryColumn_involutive (hmid : Fintype.card I = 2 * n)
    (S : powersetCard I n) : complementaryColumn (complementaryColumn S hmid) hmid = S := by
  apply Subtype.ext
  simp [complementaryColumn]

/-- The Hodge coefficient is the sign of the actual permutation sorting
the ordered subset followed by its ordered complement. -/
theorem middleHodgeCoefficient_sign (hmid : Fintype.card I = 2 * n) (S : powersetCard I n) :
    middleHodgeCoefficient hmid S =
      (((permOfDisjoint (show Disjoint S.val (complementaryColumn S hmid).val from
        disjoint_compl_right)).sign : ℤˣ) : ℤ) := by
  let b := Pi.basisFun ℂ I
  let C := complementaryColumn S hmid
  have hd : Disjoint S.val C.val := disjoint_compl_right
  have ht : disjUnion hd = topColumn hmid := by
    apply Subtype.ext
    ext i
    simp [C, complementaryColumn, topColumn]
  have hw : wedgeProduct (axisExteriorBasis n S) (axisExteriorBasis n C) =
      (permOfDisjoint hd).sign • axisExteriorBasis (n + n) (disjUnion hd) := by
    apply Subtype.ext
    change (b.exteriorPower n S : ExteriorAlgebra ℂ (I → ℂ)) *
      (b.exteriorPower n C : ExteriorAlgebra ℂ (I → ℂ)) =
        (permOfDisjoint hd).sign • (b.exteriorPower (n + n) (disjUnion hd) : ExteriorAlgebra ℂ (I → ℂ))
    rw [← ExteriorAlgebra.basis_eq_coe_basis, ← ExteriorAlgebra.basis_eq_coe_basis,
      ← ExteriorAlgebra.basis_eq_coe_basis]
    exact ExteriorAlgebra.basis_mul_of_disjoint b S C hd
  change middleVolume hmid (wedgeProduct (axisExteriorBasis n S) (axisExteriorBasis n C)) = _
  rw [hw, Units.smul_def, map_zsmul, ht]
  simp [middleVolume, Module.Basis.coord_apply]

theorem middleHodgeCoefficient_square (hmid : Fintype.card I = 2 * n) (S : powersetCard I n) :
    middleHodgeCoefficient hmid S ^ 2 = 1 := by
  rw [middleHodgeCoefficient_sign]
  have h := Int.isUnit_mul_self (permOfDisjoint
    (show Disjoint S.val (complementaryColumn S hmid).val from disjoint_compl_right)).sign.isUnit
  rw [pow_two]
  exact_mod_cast h

theorem middleHodgeCoefficient_ne_zero (hmid : Fintype.card I = 2 * n) (S : powersetCard I n) :
    middleHodgeCoefficient hmid S ≠ 0 := by
  have h := middleHodgeCoefficient_square hmid S
  intro he
  rw [he, zero_pow (by decide : 2 ≠ 0)] at h
  exact zero_ne_one h

theorem middleHodgeCoefficient_complement_product (hmid : Fintype.card I = 2 * n)
    (S : powersetCard I n) :
    middleHodgeCoefficient hmid S * middleHodgeCoefficient hmid (complementaryColumn S hmid) =
      (-1 : ℂ) ^ (n * n) := by
  have h := congrArg (middleVolume hmid)
    (wedgeProduct_sameDegree_swap n (axisExteriorBasis n S)
      (axisExteriorBasis n (complementaryColumn S hmid)))
  have hswap : middleHodgeCoefficient hmid S = (-1 : ℂ) ^ (n * n) *
      middleHodgeCoefficient hmid (complementaryColumn S hmid) := by
    simpa only [middleHodgeCoefficient, complementaryColumn_involutive, map_smul, smul_eq_mul]
      using! h
  have hc := middleHodgeCoefficient_square hmid (complementaryColumn S hmid)
  rw [pow_two] at hc
  rw [hswap, mul_assoc, hc, mul_one]

theorem middleHodge_square (hmid : Fintype.card I = 2 * n) :
    (middleHodge hmid).comp (middleHodge hmid) =
      (-1 : ℂ) ^ (n * n) • (LinearMap.id : Module.End ℂ (⋀[ℂ]^n (I → ℂ))) := by
  apply (axisExteriorBasis n).ext
  intro S
  simp only [LinearMap.comp_apply, middleHodge_basis, map_smul, smul_smul,
    complementaryColumn_involutive, middleHodgeCoefficient_complement_product,
    LinearMap.smul_apply, LinearMap.id_apply]

theorem middleHodge_axis_commutes (hmid : Fintype.card I = 2 * n) (s : evenAxisSigns I) :
    (middleHodge hmid).comp (axisExteriorRepresentation n s) =
      (axisExteriorRepresentation n s).comp (middleHodge hmid) := by
  apply (axisExteriorBasis n).ext
  intro S
  simp only [LinearMap.comp_apply, axisExteriorRepresentation_basis, middleHodge_basis,
    map_smul, complementaryColumn, axisCharacterScalar_compl, smul_smul, mul_comm]

theorem middleHodge_eigenspace_invariant (hmid : Fintype.card I = 2 * n) (z : ℂ)
    (s : evenAxisSigns I) (w : ⋀[ℂ]^n (I → ℂ)) (hw : w ∈ (middleHodge hmid).eigenspace z) :
    axisExteriorRepresentation n s w ∈ (middleHodge hmid).eigenspace z := by
  apply Module.End.mem_eigenspace_iff.mpr
  have h := LinearMap.congr_fun (middleHodge_axis_commutes hmid s) w
  simpa only [LinearMap.comp_apply, Module.End.mem_eigenspace_iff.mp hw, map_smul] using h

theorem complementaryColumn_ne_self (hmid : Fintype.card I = 2 * n) (hn : 0 < n)
    (S : powersetCard I n) : S ≠ complementaryColumn S hmid := by
  have hc : S.val.card = n := S.prop
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hc]; exact hn)
  intro he
  have hi' : i ∈ (complementaryColumn S hmid).val := (congrArg Subtype.val he) ▸ hi
  exact (Finset.mem_compl.mp hi') hi

def middleSignedVector (hmid : Fintype.card I = 2 * n) (S : powersetCard I n) (z : ℂ) :
    ⋀[ℂ]^n (I → ℂ) := axisExteriorBasis n S + (middleHodgeCoefficient hmid S / z) •
      axisExteriorBasis n (complementaryColumn S hmid)

theorem middleSignedVector_character (hmid : Fintype.card I = 2 * n)
    (S : powersetCard I n) (z : ℂ) : middleSignedVector hmid S z ∈ axisCharacterSpace n S.val := by
  apply (axisCharacterSpace n S.val).add_mem
  · exact fun s ↦ axisExteriorRepresentation_basis s S
  · apply (axisCharacterSpace n S.val).smul_mem
    intro s
    simpa only [complementaryColumn, axisCharacterScalar_compl] using
      axisExteriorRepresentation_basis s (complementaryColumn S hmid)

theorem middleSignedVector_eigen (hmid : Fintype.card I = 2 * n) (S : powersetCard I n)
    (z : ℂ) (hz : z ≠ 0) (hz₂ : z ^ 2 = (-1 : ℂ) ^ (n * n)) :
    middleHodge hmid (middleSignedVector hmid S z) = z • middleSignedVector hmid S z := by
  have hc : (middleHodgeCoefficient hmid S / z) *
      middleHodgeCoefficient hmid (complementaryColumn S hmid) = z := by
    calc
      _ = (middleHodgeCoefficient hmid S *
        middleHodgeCoefficient hmid (complementaryColumn S hmid)) / z := by ring
      _ = z ^ 2 / z := by rw [middleHodgeCoefficient_complement_product, hz₂]
      _ = z := by field_simp
  have hc' : z * (middleHodgeCoefficient hmid S / z) = middleHodgeCoefficient hmid S := by
    field_simp
  simp only [middleSignedVector, map_add, map_smul, middleHodge_basis,
    complementaryColumn_involutive, smul_add, smul_smul, hc, hc']
  exact add_comm _ _

theorem middleSignedVector_ne_zero (hmid : Fintype.card I = 2 * n) (hn : 0 < n)
    (S : powersetCard I n) (z : ℂ) : middleSignedVector hmid S z ≠ 0 := by
  have hSC := complementaryColumn_ne_self hmid hn S
  have hcoord : (axisExteriorBasis n).coord S (middleSignedVector hmid S z) = 1 := by
    simp [middleSignedVector, Module.Basis.coord_apply, hSC]
  intro hz
  rw [hz, map_zero] at hcoord
  exact zero_ne_one hcoord

/-- Each Hodge eigenspace contains the prescribed axis character
on exactly one line, including the two complementary columns at middle height. -/
theorem middle_signed_character_space (hmid : Fintype.card I = 2 * n) (hn : 0 < n)
    (S : powersetCard I n) (z : ℂ) (hz₂ : z ^ 2 = (-1 : ℂ) ^ (n * n)) :
    axisCharacterSpace n S.val ⊓ (middleHodge hmid).eigenspace z =
      Submodule.span ℂ {middleSignedVector hmid S z} := by
  have hz : z ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0)] at hz₂
    exact (pow_ne_zero (n * n) (by norm_num : (-1 : ℂ) ≠ 0)) hz₂.symm
  let b := axisExteriorBasis (I := I) n
  let C := complementaryColumn S hmid
  have hSC : S ≠ C := complementaryColumn_ne_self hmid hn S
  apply le_antisymm
  · intro w hw
    have hchar := hw.1
    have heig : middleHodge hmid w = z • w := Module.End.mem_eigenspace_iff.mp hw.2
    have hspan : w ∈ Submodule.span ℂ {b S, b C} := by
      rw [← axisCharacterSpace_eq_span_middle hmid S]
      exact hchar
    obtain ⟨a, c, hwac⟩ := Submodule.mem_span_pair.mp hspan
    rw [← hwac, map_add, map_smul, map_smul] at heig
    change a • middleHodge hmid (b S) + c • middleHodge hmid (b C) =
      z • (a • b S + c • b C) at heig
    have h := congrArg (b.coord C) heig
    simp only [b, C, middleHodge_basis, complementaryColumn_involutive, map_add, map_smul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      hSC, ite_true, ite_false, smul_eq_mul, mul_zero, mul_one,
      zero_mul, zero_add, add_zero] at h
    have hc : c = a * (middleHodgeCoefficient hmid S / z) := by
      calc
        c = (a * middleHodgeCoefficient hmid S) / z :=
          (eq_div_iff hz).mpr (by simpa only [mul_comm] using h.symm)
        _ = a * (middleHodgeCoefficient hmid S / z) := by ring
    apply Submodule.mem_span_singleton.mpr
    refine ⟨a, ?_⟩
    rw [← hwac, hc]
    dsimp [middleSignedVector, b, C]
    module
  · apply Submodule.span_le.mpr
    intro w hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    exact ⟨middleSignedVector_character hmid S z,
      Module.End.mem_eigenspace_iff.mpr (middleSignedVector_eigen hmid S z hz hz₂)⟩

theorem middle_signed_character_multiplicity_one (hmid : Fintype.card I = 2 * n) (hn : 0 < n)
    (S : powersetCard I n) (z : ℂ) (hz₂ : z ^ 2 = (-1 : ℂ) ^ (n * n)) :
    Module.finrank ℂ ↥(axisCharacterSpace n S.val ⊓ (middleHodge hmid).eigenspace z) = 1 := by
  rw [middle_signed_character_space hmid hn S z hz₂]
  exact finrank_span_singleton (middleSignedVector_ne_zero hmid hn S z)

end ClassicalFPP.SectionSix
