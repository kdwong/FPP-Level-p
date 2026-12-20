import ClassicalFPP.SectionFourTrivialComplementaryWallSequence
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Choice of the initial grading with distinct crossing times for distinct restricted roots. -/

noncomputable section

open scoped BigOperators
set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

section LinearForms

variable {J : Type*} [Fintype J]

private theorem open_set_contains_point_off_kernel (U : Set (J → ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (f : Module.Dual ℝ (J → ℝ)) (hf : f ≠ 0) : (U ∩ {v | f v ≠ 0}).Nonempty := by
  obtain ⟨v, hv⟩ := hne
  by_cases h : f v = 0
  · obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
      by_contra hn
      apply hf
      apply LinearMap.ext
      intro w
      by_contra hw
      exact hn ⟨w,hw⟩
    let a : ℝ → (J → ℝ) := fun t ↦ v + t • w
    have ha : Continuous a := continuous_const.add (continuous_id.smul continuous_const)
    have h₀ : (0 : ℝ) ∈ a ⁻¹' U := by simpa [a] using hv
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp (hU.preimage ha) 0 h₀
    have ht : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    refine ⟨a (δ / 2), hδU ht, ?_⟩
    change f (v + (δ / 2) • w) ≠ 0
    rw [map_add, map_smul, h, zero_add, smul_eq_mul]
    exact mul_ne_zero (by linarith) hw
  · exact ⟨v,hv,h⟩

/-- A nonempty open set contains a point off the kernels of finitely
many nonzero linear forms. -/
private theorem exists_off_finite_kernels (U : Set (J → ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (S : Finset (Module.Dual ℝ (J → ℝ))) (hS : ∀ f ∈ S, f ≠ 0) :
    ∃ v ∈ U, ∀ f ∈ S, f v ≠ 0 := by
  classical
  induction S using Finset.induction_on generalizing U with
  | empty => obtain ⟨v,hv⟩ := hne; exact ⟨v,hv,by simp⟩
  | @insert f S hf ih =>
    let V := U ∩ {v | f v ≠ 0}
    have hV : IsOpen V := hU.inter (isOpen_ne.preimage f.continuous_of_finiteDimensional)
    have hV₀ : V.Nonempty := open_set_contains_point_off_kernel U hU hne f (hS f (Finset.mem_insert_self f S))
    obtain ⟨v,hv,hvS⟩ := ih V hV hV₀ (fun g hg ↦ hS g (Finset.mem_insert_of_mem hg))
    refine ⟨v,hv.1,?_⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact hv.2
    · exact hvS g hg

/-- Distinct members of a finite family of linear forms have distinct
values at some point of any prescribed nonempty open set. -/
theorem finite_linearForms_separate_in_open (U : Set (J → ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (S : Finset (Module.Dual ℝ (J → ℝ))) :
    ∃ v ∈ U, ∀ l ∈ S, ∀ m ∈ S, l v = m v → l = m := by
  classical
  let P := (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2)
  let T := P.image (fun p ↦ p.1 - p.2)
  have hT (f : Module.Dual ℝ (J → ℝ)) (hf : f ∈ T) : f ≠ 0 := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hf
    exact sub_ne_zero.mpr (Finset.mem_filter.mp hp).2
  obtain ⟨v,hv,hvT⟩ := exists_off_finite_kernels U hU hne T hT
  refine ⟨v,hv,?_⟩
  intro l hl m hm hval
  by_contra h
  have hdiff : l - m ∈ T := Finset.mem_image.mpr
    ⟨(l,m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hl,hm⟩,h⟩, rfl⟩
  exact hvT (l - m) hdiff (sub_eq_zero.mpr hval)

end LinearForms

section Gradings

variable {n m R l b : ℕ}

local notation "J" => Lemma47SplitBlock R l b
local notation "I" => (@lemma47SplitBlockAxes R l b)
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

local notation "movingAxes" e:max S:max => (Finset.map (plateauTrivialLineAxis e) S)
local notation "slopes" e:max S:max => (trivialLineMovingGrading (movingAxes e S))

private def unsignedGradeForm (axes : Fin m ⊕ Sigma I ≃ Fin n) (i : Fin n) :
    Module.Dual ℝ (J → ℝ) :=
  Sum.elim (fun _ : Fin m ↦ 0)
    (fun k : Sigma I ↦ LinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) k.1) (Equiv.symm axes i)

/-- The signed grade of an original axis as a linear form on the
chosen block levels. -/
def signedBlockGradeForm (axes : Fin m ⊕ Sigma I ≃ Fin n) (i : Ax) :
    Module.Dual ℝ (J → ℝ) :=
  Sum.elim (unsignedGradeForm axes) (fun q ↦ -unsignedGradeForm axes q) i

theorem signedBlockGradeForm_apply (e : Fin m ⊕ Sigma I ≃ Fin n) (i : Ax) (g : J → ℝ) :
    signedBlockGradeForm e i g = w (lemma47SplitAxis I e g) i := by
  have h (q : Fin n) : unsignedGradeForm e q g = lemma47SplitAxis I e g q := by
    unfold unsignedGradeForm lemma47SplitAxis
    simp only [Function.comp_apply]
    cases Equiv.symm e q <;> rfl
  cases i <;> simp [signedBlockGradeForm, OrdinaryInduction.splitDiagonalWeights, h]

/-- The normalized linear form giving the crossing time for each pair
of distinct slopes. -/
def complementaryWallTimeForm (axes : Fin m ⊕ Sigma I ≃ Fin n)
    (moving : Finset (Fin b)) (i j : Ax) : Module.Dual ℝ (J → ℝ) :=
  (w (slopes axes moving) j - w (slopes axes moving) i)⁻¹ •
    (signedBlockGradeForm axes j - signedBlockGradeForm axes i)

theorem complementaryWallTimeForm_apply (e : Fin m ⊕ Sigma I ≃ Fin n) (S : Finset (Fin b))
    (i j : Ax) (g : J → ℝ) :
    complementaryWallTimeForm e S i j g =
      complementaryWallTime (lemma47SplitAxis I e g) (movingAxes e S) i j := by
  simp [complementaryWallTimeForm, complementaryWallTime, signedBlockGradeForm_apply, div_eq_inv_mul]

/-- The original levels can be chosen so that identical wall times
come only from identical restricted root forms. The choice still
refines the fixed moving-line grading. -/
theorem exists_plateauTrivialLine_separated_wallTimes_preserving_order
    (e : Fin m ⊕ Sigma I ≃ Fin n) (S : Finset (Fin b))
    (g₀ : J → ℝ) (hg₀ : ∀ i, 0 < g₀ i) (hi₀ : Function.Injective g₀)
    (hr₀ : ∀ i j : Ax, w (slopes e S) i < w (slopes e S) j →
      w (lemma47SplitAxis I e g₀) i < w (lemma47SplitAxis I e g₀) j) :
    ∃ g : J → ℝ, (∀ i, 0 < g i) ∧ Function.Injective g ∧
      (∀ i j, g₀ i < g₀ j → g i < g j) ∧
      (∀ i j : Ax, w (slopes e S) i < w (slopes e S) j →
        w (lemma47SplitAxis I e g) i < w (lemma47SplitAxis I e g) j) ∧
      ∀ i j u v : Ax, w (slopes e S) i < w (slopes e S) j → w (slopes e S) u < w (slopes e S) v →
        complementaryWallTime (lemma47SplitAxis I e g) (movingAxes e S) i j =
          complementaryWallTime (lemma47SplitAxis I e g) (movingAxes e S) u v →
        complementaryWallTimeForm e S i j = complementaryWallTimeForm e S u v := by
  classical
  let V : Set (J → ℝ) := {g | (∀ i, 0 < g i) ∧ Function.Injective g ∧
    (∀ i j, g₀ i < g₀ j → g i < g j) ∧
    ∀ i j : Ax, w (slopes e S) i < w (slopes e S) j → signedBlockGradeForm e i g < signedBlockGradeForm e j g}
  have hpos : IsOpen {g : J → ℝ | ∀ i, 0 < g i} := by
    rw [show {g : J → ℝ | ∀ i, 0 < g i} = ⋂ i ∈ (Finset.univ : Finset J), {g | 0 < g i} from by ext; simp]
    exact isOpen_biInter_finset fun i _ ↦ isOpen_lt continuous_const (continuous_apply i)
  have hinj : IsOpen {g : J → ℝ | Function.Injective g} := by
    rw [show {g : J → ℝ | Function.Injective g} = ⋂ p ∈ ((Finset.univ : Finset (J × J)).filter
      (fun p ↦ p.1 ≠ p.2)), {g | g p.1 ≠ g p.2} from by
        ext g
        constructor
        · intro h
          simp only [Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
          intro p hp
          exact h.ne hp
        · intro h i j he
          by_contra hne
          have hh := Set.mem_iInter.mp h (i,j)
          exact (Set.mem_iInter.mp hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩)) he]
    exact isOpen_biInter_finset fun p _ ↦ isOpen_ne_fun (continuous_apply p.1) (continuous_apply p.2)
  let P := (Finset.univ : Finset (Ax × Ax)).filter (fun p ↦ w (slopes e S) p.1 < w (slopes e S) p.2)
  have href : IsOpen {g : J → ℝ | ∀ i j : Ax, w (slopes e S) i < w (slopes e S) j →
      signedBlockGradeForm e i g < signedBlockGradeForm e j g} := by
    rw [show {g : J → ℝ | ∀ i j : Ax, w (slopes e S) i < w (slopes e S) j →
        signedBlockGradeForm e i g < signedBlockGradeForm e j g} =
      ⋂ p ∈ P, {g | signedBlockGradeForm e p.1 g < signedBlockGradeForm e p.2 g} from by
        ext g
        simp only [Set.mem_iInter, P, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        exact ⟨fun h p ↦ h p.1 p.2, fun h i j ↦ h (i,j)⟩]
    exact isOpen_biInter_finset fun p _ ↦ isOpen_lt (signedBlockGradeForm e p.1).continuous_of_finiteDimensional
      (signedBlockGradeForm e p.2).continuous_of_finiteDimensional
  let O := (Finset.univ : Finset (J × J)).filter (fun p ↦ g₀ p.1 < g₀ p.2)
  have hord : IsOpen {g : J → ℝ | ∀ i j, g₀ i < g₀ j → g i < g j} := by
    rw [show {g : J → ℝ | ∀ i j, g₀ i < g₀ j → g i < g j} =
      ⋂ p ∈ O, {g | g p.1 < g p.2} from by
        ext g
        simp only [Set.mem_iInter, O, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        exact ⟨fun h p ↦ h p.1 p.2, fun h i j ↦ h (i,j)⟩]
    exact isOpen_biInter_finset fun p _ ↦ isOpen_lt (continuous_apply p.1) (continuous_apply p.2)
  have hV : IsOpen V := hpos.inter (hinj.inter (hord.inter href))
  have hV₀ : V.Nonempty :=
    ⟨g₀,hg₀,hi₀,fun _ _ h ↦ h,by simpa only [signedBlockGradeForm_apply] using hr₀⟩
  let T := P.image (fun p ↦ complementaryWallTimeForm e S p.1 p.2)
  obtain ⟨g,hg,ht⟩ := finite_linearForms_separate_in_open V hV hV₀ T
  refine ⟨g,hg.1,hg.2.1,hg.2.2.1,by simpa only [signedBlockGradeForm_apply] using hg.2.2.2,?_⟩
  intro i j u v hij huv h
  apply ht (complementaryWallTimeForm e S i j) (Finset.mem_image.mpr
    ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,rfl⟩)
    (complementaryWallTimeForm e S u v) (Finset.mem_image.mpr
    ⟨(u,v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,huv⟩,rfl⟩)
  simpa only [complementaryWallTimeForm_apply] using h

/-- There is a choice of separated wall times with the moving blocks
above the other blocks. -/
theorem exists_plateauTrivialLine_separated_wallTimes (e : Fin m ⊕ Sigma I ≃ Fin n) (S : Finset (Fin b)) :
    ∃ g : J → ℝ, (∀ i, 0 < g i) ∧ Function.Injective g ∧
      (∀ i j : Ax, w (slopes e S) i < w (slopes e S) j →
        w (lemma47SplitAxis I e g) i < w (lemma47SplitAxis I e g) j) ∧
      ∀ i j u v : Ax, w (slopes e S) i < w (slopes e S) j → w (slopes e S) u < w (slopes e S) v →
        complementaryWallTime (lemma47SplitAxis I e g) (movingAxes e S) i j =
          complementaryWallTime (lemma47SplitAxis I e g) (movingAxes e S) u v →
        complementaryWallTimeForm e S i j = complementaryWallTimeForm e S u v := by
  obtain ⟨g₀,hg₀,hi₀,hr₀⟩ := exists_plateauTrivialLine_refining_splitGrading e S
  obtain ⟨g,hg,hi,_,hr,hs⟩ :=
    exists_plateauTrivialLine_separated_wallTimes_preserving_order e S g₀ hg₀ hi₀ hr₀
  exact ⟨g,hg,hi,hr,hs⟩
end Gradings
end ClassicalFPP.SectionFour
