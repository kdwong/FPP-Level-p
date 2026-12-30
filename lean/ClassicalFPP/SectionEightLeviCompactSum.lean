import ClassicalFPP.SectionEightCompactRho
import ClassicalFPP.CompactBottomCartan

/-! The compact half-sum on a level of a diagonal grading. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix

variable {n d : ℕ}

/-- Only differences with both endpoints on the same level contribute
to the compact half-sum of the Levi. -/
theorem equal_level_coefficient {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : Basis (Fin n) ℂ V) (g : Fin n → ℂ) (k : Fin n) :
    e.repr (∑ p ∈ pairs n, if g p.1 = g p.2 then difference e p else 0) k =
      ∑ j ∈ Finset.univ.filter (fun j ↦ g j = g k),
        ((if k < j then 1 else 0 : ℂ) + (if j < k then -1 else 0)) := by
  let a := fun i j ↦ if g i = g j then (1 : ℂ) else 0
  let b := fun i j ↦ if g i = g j then (-1 : ℂ) else 0
  rw [map_sum,Finsupp.finsetSum_apply,Finset.sum_filter]
  refine Eq.trans ?_ ((incidence a b k).trans ?_)
  · apply Finset.sum_congr rfl
    intro p _
    by_cases hg : g p.1 = g p.2
    · simp only [if_pos hg,difference,map_sub,Finsupp.sub_apply,Basis.repr_self,
        Finsupp.single_apply,a,b]
      split_ifs <;> ring
    simp [a,b,hg]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : g j = g k
  · simp [a,b,h]
  simp [a,b,h,Ne.symm h]

/-- On a level of cardinality $d$, in its induced order, twice the
compact half-sum is $(d-1,d-3,\ldots,1-d)$. -/
theorem equal_level_count (g : Fin n → ℂ) (f : Fin d → Fin n)
    (hf : StrictMono f) (k : Fin d)
    (hlevel : ∀ j, g j = g (f k) ↔ j ∈ Set.range f) :
    (∑ j ∈ Finset.univ.filter (fun j ↦ g j = g (f k)),
        ((if f k < j then 1 else 0 : ℂ) + (if j < f k then -1 else 0))) =
      (d : ℂ) - 1 - 2 * k.val := by
  have he : Finset.univ.filter (fun j ↦ g j = g (f k)) = Finset.univ.image f := by
    ext j
    simp [hlevel,Set.mem_range]
  rw [he,Finset.sum_image hf.injective.injOn]
  simp only [hf.lt_iff_lt]
  exact (difference_sum (Pi.basisFun ℂ (Fin d)) k).symm.trans
    (difference_count (Pi.basisFun ℂ (Fin d)) k)

namespace StarCoordinates
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  (C : StarCoordinates D n) {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} (T : BottomLayerCartan D Q)

theorem levi_compact_rho :
    2 • T.leviRhoCompact = ∑ p ∈ pairs n,
      if C.basis p.1 T.compactGrading = C.basis p.2 T.compactGrading then
        difference C.basis p else 0 := by
  have he := congrArg (fun s : Finset (Module.Dual ℂ D.h) ↦ ∑ v ∈ s, if v T.compactGrading = 0 then v else 0)
    C.compact_positive_image
  rw [Finset.sum_image (cartanRoot_toLinear_injective D.h).injOn,
    Finset.sum_image (difference_inj C.basis)] at he
  simp only [difference,LinearMap.sub_apply,sub_eq_zero] at he
  rw [BottomLayerCartan.leviRhoCompact,two_smul,← add_smul,
    show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,one_smul]
  refine Eq.trans ?_ he
  have heval (α : D.h.root) : (α.val : Module.Dual ℂ D.h) T.compactGrading = α.val T.compactGrading := rfl
  simp only [Finset.sum_filter,ite_and,heval]

theorem compact_level_coefficient (f : Fin d → Fin n)
    (hf : StrictMono f) (k : Fin d)
    (hlevel : ∀ j, C.basis j T.compactGrading = C.basis (f k) T.compactGrading ↔
      j ∈ Set.range f) :
    C.basis.repr (2 • T.leviRhoCompact) (f k) = (d : ℂ) - 1 - 2 * k.val := by
  rw [C.levi_compact_rho T]
  exact (equal_level_coefficient C.basis (fun j ↦ C.basis j T.compactGrading) (f k)).trans
    (equal_level_count _ f hf k hlevel)

end StarCoordinates
end ClassicalFPP.SectionEight
