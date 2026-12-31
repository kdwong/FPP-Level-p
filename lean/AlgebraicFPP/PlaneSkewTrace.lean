import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSkewChart

/-! The trace on the nilradical is the sum of the degrees of its independent
alternating entries. -/
noncomputable section
open Module Matrix
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.PlaneEnd
variable {ι Ω g : Type} [LieRing g] [LieAlgebra ℂ g]
    {d h : ι → ℝ} {H : g}

namespace SkewChart
variable (C : SkewChart d h H) (P : PositivePairs d h Ω)
    {W : Type} [AddCommGroup W] [Module ℂ W] (j : W →ₗ[ℂ] g)

def readEntries : W →ₗ[ℂ] Ω → ℂ :=
  LinearMap.pi fun k ↦ (Matrix.entryLinearMap ℂ ℂ (P.a k) (P.b k)).comp (C.form.comp j)

theorem entries_injective (hj : Function.Injective j)
    (hr : LinearMap.range j = positiveAdjointSpace H) :
    Function.Injective (C.readEntries P j) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  have hz (k : Ω) : C.form (j w) (P.a k) (P.b k) = 0 := congrFun hw k
  apply hj
  apply C.inj
  rw [map_zero,map_zero]
  ext p q
  change C.form (j w) p q = 0
  by_cases he : p = q
  · subst q
    have he' := C.skew (j w) p p
    linear_combination he'/2
  by_cases he' : d p + d q = 0
  · rcases lt_or_ge (h p + h q) 0 with hh|hh
    · obtain ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := P.full p q he he' hh
      · exact hz k
      · rw [C.skew,hz,neg_zero]
    exact C.vanishes hh _ (hr ▸ (show j w ∈ LinearMap.range j from ⟨_,rfl⟩))
  exact C.support _ _ _ he'

theorem entries_surjective [Fintype Ω]
    (hr : LinearMap.range j = positiveAdjointSpace H) :
    Function.Surjective (C.readEntries P j) := by
  have h (k : Ω) : (Pi.basisFun ℂ Ω) k ∈ LinearMap.range (C.readEntries P j) := by
    obtain ⟨X,hX,hb⟩ := C.basis_element P k
    rw [← hr] at hX
    obtain ⟨w,rfl⟩ := hX
    refine ⟨w,?_⟩
    funext l
    change C.form (j w) (P.a l) (P.b l) = _
    rw [hb,Pi.basisFun_apply,Pi.single_apply,skewEntry,of_apply]
    have hne : ¬ (P.b l = P.a k ∧ P.a l = P.b k) := fun u ↦ P.oriented l k u.2 u.1
    by_cases he : l = k
    · subst l; simp [hne]
    have h' : ¬ (P.a l = P.a k ∧ P.b l = P.b k) := fun u ↦ he (P.unique l k u.1 u.2)
    simp [he,hne,h']
  apply LinearMap.range_eq_top.mp
  rw [← (Pi.basisFun ℂ Ω).span_eq]
  exact le_antisymm (by rw [(Pi.basisFun ℂ Ω).span_eq];exact le_top)
    (Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩;exact h k))

include C in
theorem radical_trace [Fintype Ω] (hj : Function.Injective j)
    (hr : LinearMap.range j = positiveAdjointSpace H)
    (A : End ℂ W) (ha : ∀ w, j (A w) = ⁅H,j w⁆) :
    LinearMap.trace ℂ W A = ∑ k, (↑(-(h (P.a k) + h (P.b k))):ℂ) := by
  let u := LinearEquiv.ofBijective (C.readEntries P j)
    ⟨C.entries_injective P j hj hr,C.entries_surjective P j hr⟩
  rw [← LinearMap.trace_conj' A u]
  refine LieCochain.trace_eq_sum_of_eigenbasis _ (Pi.basisFun ℂ Ω) _ ?_
  intro k
  funext l
  let w := u.symm ((Pi.basisFun ℂ Ω) k)
  have he : C.form (j w) (P.a l) (P.b l) = (Pi.basisFun ℂ Ω) k l :=
    congrFun (u.apply_symm_apply ((Pi.basisFun ℂ Ω) k)) l
  change C.form (j (A w)) (P.a l) (P.b l) =
    (↑(-(h (P.a k) + h (P.b k))):ℂ) * (Pi.basisFun ℂ Ω) k l
  rw [ha,C.action,he,Pi.basisFun_apply,Pi.single_apply]
  split
  · subst l;rfl
  simp

#print axioms radical_trace
end SkewChart
end ClassicalFPP.SectionSeven.PlaneEnd
