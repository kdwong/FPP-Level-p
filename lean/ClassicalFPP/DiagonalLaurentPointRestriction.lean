import ClassicalFPP.SectionFourLemma47DiagonalCoordinate
import ClassicalFPP.CompactTorusPoints
import ClassicalFPP.RationalSemisimple

/-! Complete reducibility and lifting of characters for the diagonal Laurent torus. -/

noncomputable section
open ClassicalFPP.RationalComodule Representation WithConv
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable (n : ℕ)
local notation "D" => (Fin n → ℂˣ)
local notation "T" => DiagonalLaurentCoordinate (Fin n)
local notation "ev" => SectionFour.diagonalLaurentEvaluation n

private def characters : D →* (Multiplicative (Fin n → ℤ) →* ℂ) where
  toFun z :=
    { toFun := fun β ↦ ∏ i, (((z i) ^ β.toAdd i : ℂˣ) : ℂ)
      map_one' := by simp
      map_mul' := fun α β ↦ by
        change (∏ i, (((z i) ^ (α.toAdd i + β.toAdd i) : ℂˣ) : ℂ)) = _
        simp only [zpow_add, Units.val_mul, Finset.prod_mul_distrib] }
  map_one' := by ext β; simp
  map_mul' z w := by
    apply MonoidHom.ext
    intro β
    change (∏ i, ((((z i * w i) ^ β.toAdd i) : ℂˣ) : ℂ)) = _
    simp only [mul_zpow, Units.val_mul, Finset.prod_mul_distrib, MonoidHom.mul_apply]
    rfl

/-- The full complex diagonal torus acts by evaluation of Laurent polynomials. -/
def diagonalLaurentPointHom : D →* WithConv (T →ₐ[ℂ] ℂ) :=
  (AddMonoidAlgebra.liftMulEquiv (R := ℂ) (M := Fin n → ℤ) (A := ℂ)).toMonoidHom.comp
    (characters n)

@[simp] theorem diagonalLaurentPointHom_apply (z : D) :
    (diagonalLaurentPointHom n z).ofConv = ev z := rfl

private def rowCharacter (β : Fin n → ℤ) : D →* ℂ where
  toFun z := ev z (diagonalLaurentMonomial β)
  map_one' := by simp [SectionFour.diagonalLaurentEvaluation_monomial]
  map_mul' z w := by
    simp only [SectionFour.diagonalLaurentEvaluation_monomial, Pi.mul_apply,
      mul_zpow, Units.val_mul, Finset.prod_mul_distrib]

/-- Full diagonal evaluations separate the Laurent coordinate algebra. -/
theorem diagonalLaurentEvaluation_separating : SeparatingPointFamily (ev) := by
  have hinj : Function.Injective (rowCharacter n) := by
    intro α β h
    by_contra hne
    obtain ⟨z, hz⟩ := SectionFour.diagonalLaurentEvaluation_separates_monomials n α β hne
    exact hz (congrArg (fun χ : D →* ℂ ↦ χ z) h)
  have hli := (linearIndependent_monoidHom D ℂ).comp (rowCharacter n) hinj
  have he (a : T) :
      Finsupp.linearCombination ℂ (fun β ↦ ((rowCharacter n β : D →* ℂ) : D → ℂ)) a.coeff =
        fun z ↦ ev z a := by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => ext z; simp
    | add a b ha hb =>
      rw [AddMonoidAlgebra.coeff_add, map_add, ha, hb]
      ext z
      exact (map_add (ev z) a b).symm
    | single β c =>
      ext z
      have hs : (AddMonoidAlgebra.single β c : T) = c • diagonalLaurentMonomial β := by
        simp [AddMonoidAlgebra.smul_single]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.linearCombination_single,
        Pi.smul_apply, rowCharacter, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [hs, map_smul]
  intro a b h
  apply AddMonoidAlgebra.coeff_injective
  apply (linearIndependent_iff_injective_finsuppLinearCombination.mp hli)
  exact (he a).trans ((funext h).trans (he b).symm)

/-- Every rational Laurent representation restricts completely reducibly
to the full complex diagonal torus. -/
theorem diagonalLaurentPointRepresentation_semisimple
    {V : Type*} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ T V) :
    IsSemisimpleRepresentation ((pointRepresentation c).comp (diagonalLaurentPointHom n)) :=
  restriction_semisimple (diagonalLaurentPointHom n)
    (diagonalLaurentEvaluation_separating n) (CompactTorus.isLinearlyReductive (Fin n)) c

/-- A character vector in the image of a torus-equivariant map has a preimage
with the same character. The target action need not be supplied as a comodule. -/
theorem diagonalLaurent_lift_character
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ T V) (e : D → Module.End ℂ W)
    (f : V →ₗ[ℂ] W) (hf : ∀ z v, f (atPoint (ev z) c v) = e z (f v))
    (χ : D → ℂ) (w : W) (hw : ∀ z, e z w = χ z • w)
    (himage : w ∈ f.range) :
    ∃ v : V, f v = w ∧ ∀ z, atPoint (ev z) c v = χ z • v := by
  let ρ := (pointRepresentation c).comp (diagonalLaurentPointHom n)
  letI := diagonalLaurentPointRepresentation_semisimple n c
  let N : Subrepresentation ρ :=
    { toSubmodule := f.ker
      apply_mem_toSubmodule := fun z v hv ↦ by
        change f (atPoint (ev z) c v) = 0
        rw [hf, show f v = 0 from hv, map_zero] }
  obtain ⟨C, hC⟩ := exists_isCompl N
  obtain ⟨x, hx⟩ := himage
  have htop : N.toSubmodule ⊔ C.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hC.sup_eq_top
  have hdis : N.toSubmodule ⊓ C.toSubmodule = ⊥ :=
    congrArg Subrepresentation.toSubmodule hC.inf_eq_bot
  obtain ⟨x₀, hx₀, v, hv, he⟩ := Submodule.mem_sup.mp (htop ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ V)))
  have hfv : f v = w := by
    rw [← he, map_add, show f x₀ = 0 from hx₀, zero_add] at hx
    exact hx
  refine ⟨v, hfv, fun z ↦ sub_eq_zero.mp ?_⟩
  have hz : ρ z v - χ z • v ∈ N.toSubmodule ⊓ C.toSubmodule := by
    constructor
    · change f (atPoint (ev z) c v - χ z • v) = 0
      rw [map_sub, map_smul, hf, hfv, hw, sub_self]
    · exact C.toSubmodule.sub_mem (C.apply_mem_toSubmodule z hv) (C.toSubmodule.smul_mem _ hv)
  rw [hdis] at hz
  exact hz

end ClassicalFPP
