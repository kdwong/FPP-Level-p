import AlgebraicFPP.SpinResidualObstruction
import AlgebraicFPP.IntegralRowOrder
import Mathlib.Tactic.FinCases

/-! The integral rows (1,0,0 | 0) in signature (6,3). -/
noncomputable section
open Langlands.HarishChandra Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 750000
namespace ClassicalFPP.SectionSix.SixThree
open SectionSeven

def top : Weight 3 := fun i ↦ if i = 0 then 1 else 0
def bot : Weight 1 := fun _ ↦ 0

theorem decreasing : Antitone top := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [top]

theorem constant : Antitone bot := fun _ _ _ ↦ le_rfl

theorem dimensions : 2 * zeroLength bot + 1 ≤ 2 * zeroLength top + 0 := by decide

abbrev Ind := FullIndex 3 1 0 1
abbrev outer : Ind := .inl (.inl 0)
abbrev a : Ind := .inl (.inl 1)
abbrev b : Ind := .inl (.inl 2)
abbrev c : Ind := .inl (.inr 0)

private theorem sites63 : sites top bot 0 1 = {5,2,0,1} := by
  have h : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  have h' : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  rw [sites,rowSites,rowSites,h,h']
  rfl

theorem contents (i : Ind) :
    integralContents top bot 0 1 i = if i = outer then 3/2 else 0 := by
  rcases i with (i | j) | z
  · fin_cases i <;>
      norm_num [integralContents,rowContent,sites63,content,rawContent,
        site,top,outer,Multiset.filter_cons,Multiset.count_cons,Multiset.filter_singleton]
  · fin_cases j
    have ht := (sites_swap top bot 0 1).trans sites63
    norm_num [integralContents,rowContent,ht,content,rawContent,
      site,bot,outer,Multiset.filter_cons,Multiset.count_cons,Multiset.filter_singleton,
      Sum.inr_ne_inl]
  · exact Fin.elim0 z.1

def exponents : Exponents (smallRow bot (zeroLength top) 0 1) 1 where
  y := fun _ ↦ 0
  x := fun k ↦ if k.val = 0 then 10/3 else 0
  odd := ∅
  count := by decide
  planes := fun _ ↦ le_rfl
  lines := by intro k; split <;> norm_num

abbrev datum := retainedDatum constant dimensions exponents

theorem moves : ∃ J, datum.Admissible J := by
  let o : Fin datum.f := ⟨0, by decide⟩
  refine ⟨{o},Finset.singleton_nonempty o,?_,?_,?_,?_,?_⟩
  · exact fun h ↦ False.elim ((by decide : datum.d ≠ 0) h)
  · intro i hi _
    obtain rfl := Finset.mem_singleton.mp hi
    change ((1 : ℕ) : ℝ) / 2 < 10/3
    norm_num
  · intro i hi j hj hij
    exact (hij ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)).elim
  · intro i hi j hj
    have h : j.val ≠ 0 := fun h ↦ hj (Finset.mem_singleton.mpr (Fin.ext h))
    obtain rfl := Finset.mem_singleton.mp hi
    change (1 : ℝ) < 10/3 - (if j.val = 0 then 10/3 else 0)
    rw [if_neg h]
    norm_num
  · intro _ _ k
    exact Fin.elim0 k

/-- The Weyl orbit of the three retained coordinates. -/
def TailSpectrum (v : Ind → ℝ) : Prop :=
  (|v a| = 10/3 ∧ v b = 0 ∧ v c = 0) ∨
  (v a = 0 ∧ |v b| = 10/3 ∧ v c = 0) ∨
  (v a = 0 ∧ v b = 0 ∧ |v c| = 10/3)

theorem spectrum {v : Ind → ℝ} (hv : TailSpectrum v) :
    RetainedSpectrum top bot 0 1 datum v := by
  intro f hf
  change (∑ i : Fin 3, f 0 (if i.val = 0 then 10/3 else 0)) +
    (∑ i : Fin 0, (f (datum.center i) (datum.y i) + f (datum.center i) (-datum.y i))) =
    ∑ j : FullIndex 2 1 0 1, _
  simp only [FullIndex,Fintype.sum_sum_type,Fin.sum_univ_three,Fin.sum_univ_two,
    Fin.sum_univ_one,Fintype.sum_empty,add_zero]
  let g (i : Ind) := f (integralContents top bot 0 1 i)
    (splitDifference (integralContents top bot 0 1 i) (v i))
  change f 0 (10/3) + f 0 0 + f 0 0 = g a + g b + g c
  have ha : g a = f 0 |v a| := by simp [g,contents,a,outer,splitDifference]
  have hb : g b = f 0 |v b| := by simp [g,contents,b,outer,splitDifference]
  have hc : g c = f 0 |v c| := by simp [g,contents,c,outer,splitDifference]
  rw [ha,hb,hc]
  rcases hv with ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ <;> simp [h,k,l,hf]

variable {A g B : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {Q : ProperThetaStableParabolic P B}
  {X : HC.{0} ρ.pair} {μ : CompactType A}
  {E : Basis (Fin 3 ⊕ Fin 1) ℂ D.h}
  (R : SpinTorus D E) (s : PlaneSigns 3 1 0 1)

theorem no_ordered_signs (hz : R.z ≠ Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A))
    (ha : IsolatedAxis D X μ (integralRows (s.basis E.dualBasis) top bot) (E (.inr 0)))
    (f : Basis Ind ℂ (Dual ℂ Q.C.h)) (ψ : Dual ℂ Q.C.h)
    (hv : TailSpectrum (fun i ↦ (f.repr ψ i).re)) :
    ¬ IntegralCartan.OrderedSigns (Q := Q) decreasing constant (s.basis E.dualBasis) f X μ ψ := by
  rw [IntegralCartan.OrderedSigns,dif_pos dimensions]
  intro h
  obtain ⟨o,ho,d⟩ := h exponents (spectrum hv) moves
  exact d.obstruction R s hz 0 (by decide) ⟨0,by decide⟩ ha

#print axioms no_ordered_signs

end ClassicalFPP.SectionSix.SixThree
