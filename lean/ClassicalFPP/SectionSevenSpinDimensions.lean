import ClassicalFPP.SectionSevenSignGroup
import ClassicalFPP.SpinRepresentations
import ClassicalFPP.InvolutionProjection

/-! Spin dimensions, including Spin(1), in the exterior realization. -/

noncomputable section
open scoped Classical
open Module ClassicalFPP.SpinClifford
set_option autoImplicit false
namespace ClassicalFPP.SectionSeven

variable {I : Type} [Fintype I] {X : Type*} [AddCommGroup X] [Module ℂ X]

theorem exterior_finrank (I : Type) [Fintype I] :
    finrank ℂ (standardSpace I) = 2 ^ (Fintype.card I / 2) := by
  rw [finrank_eq_card_basis (Pi.basisFun ℂ (Fin (Fintype.card I / 2))).ExteriorAlgebra,
    Fintype.card_finset, Fintype.card_fin]

theorem odd_spin_dimension (ho : Odd (Fintype.card I)) :
    finrank ℂ (standardSpace I) = spinDimension (Fintype.card I) := by
  rw [exterior_finrank, spinDimension]
  obtain ⟨k,hk⟩ := ho
  congr 1
  omega

theorem volume_complement (P : End ℂ X) (hP : P * P = 1) (ε : ℂ) (hε : ε * ε = 1) :
    IsCompl (P.eigenspace ε) (P.eigenspace (-ε)) := by
  constructor
  · refine Submodule.disjoint_def.mpr fun x hx hy ↦ ?_
    have he : (⟨x,hx⟩ : P.eigenspace ε) = 0 :=
      (involutionProjection_coe P hP ε hε ⟨x,hx⟩).symm.trans
        (involutionProjection_opposite P hP ε hε ⟨x,hy⟩)
    exact congrArg Subtype.val he
  apply codisjoint_iff.mpr
  apply top_unique
  intro x _
  exact Submodule.mem_sup.mpr ⟨_, (involutionProjection P hP ε hε x).property,
    _, (involutionProjection P hP (-ε) (by simpa using hε) x).property,
    involutionProjection_add_opposite P hP ε hε x⟩

theorem half_spin_dimension [LinearOrder I] [Nonempty I] (he : Even (Fintype.card I))
    (F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ (standardSpace I)) (ε : ℂ) (hε : ε * ε = 1) :
    finrank ℂ (chirality F ε) = spinDimension (Fintype.card I) := by
  let _ : Module.Finite ℂ (standardSpace I) :=
    Module.Finite.of_basis (Pi.basisFun ℂ (Fin (Fintype.card I / 2))).ExteriorAlgebra
  let i := Classical.arbitrary I
  have h : finrank ℂ (chirality F ε) + finrank ℂ (chirality F (-ε)) =
      finrank ℂ (standardSpace I) :=
    Submodule.finrank_add_eq_of_isCompl (volume_complement (volume F) (volume_square F) ε hε)
  have hc : Fintype.card I / 2 = (Fintype.card I - 1) / 2 + 1 := by
    have := Fintype.card_pos (α := I)
    obtain ⟨k,hk⟩ := he
    omega
  have hd : 2 ^ (Fintype.card I / 2) = spinDimension (Fintype.card I) * 2 := by
    rw [hc, pow_succ, spinDimension]
  rw [← (halfMultiplicationEquiv F he ε i).finrank_eq, exterior_finrank, hd] at h
  omega

end ClassicalFPP.SectionSeven
