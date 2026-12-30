import AlgebraicFPP.Symplectic.Reflection

/-! Simultaneous Cayley transforms for commuting rank-one subalgebras. -/
noncomputable section
open LieAlgebra
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 2550
namespace ClassicalFPP.InnerConjugacy

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]

/-- The two exponentials send $E+F$ to $T$. They act trivially on the
common centralizer and on the center of the enveloping algebra. -/
theorem cayley_of_sl2 {T E F : g} (ht : IsSl2Triple T E F)
    (he : IsNilpotent (ad ℂ g E)) (hf : IsNilpotent (ad ℂ g F)) :
    ∃ U : g ≃ₗ⁅ℂ⁆ g, FixesCenter U ∧ U (E+F) = T ∧
      ∀ v : g, ⁅E,v⁆ = 0 → ⁅F,v⁆ = 0 → U v = v := by
  let Y := (-(2:ℂ)⁻¹) • F
  have hy : IsNilpotent (ad ℂ g Y) := by
    rw [show Y = (-(2:ℂ)⁻¹) • F from rfl,map_smul]
    exact nil_smul hf _
  have hET : ⁅E,T⁆ = -((2:ℂ) • E) := by
    rw [← lie_skew E,ht.lie_h_e_nsmul,two_smul ℂ,two_smul ℕ]
  have hYT : ⁅Y,T⁆ = -F := by
    change ⁅(-(2:ℂ)⁻¹) • F,T⁆ = -F
    rw [smul_lie,← lie_skew F,ht.lie_h_f_nsmul,neg_neg,two_smul ℕ]
    module
  have hYF : ⁅Y,F⁆ = 0 := by
    change ⁅(-(2:ℂ)⁻¹) • F,F⁆ = 0
    rw [smul_lie,lie_self,smul_zero]
  have h₁ : flow he 1 (E+F) = T + F := by
    rw [map_add,flow_two he E (by rw [lie_self,lie_zero]),
      flow_three he F (by rw [ht.lie_e_f,hET,lie_neg,lie_smul,lie_self,smul_zero,neg_zero]),
      lie_self,ht.lie_e_f,hET]
    module
  refine ⟨(flow he 1).trans (flow hy 1),(flow_center he 1).trans (flow_center hy 1),?_,?_⟩
  · change flow hy 1 (flow he 1 (E+F)) = T
    rw [h₁,map_add,flow_two hy T (by rw [hYT,lie_neg,hYF,neg_zero]),
      flow_two hy F (by rw [hYF,lie_zero]),hYT,hYF]
    abel
  intro v hE hF
  have hY : ⁅Y,v⁆ = 0 := by rw [show Y = (-(2:ℂ)⁻¹) • F from rfl,smul_lie,hF,smul_zero]
  change flow hy 1 (flow he 1 v) = v
  rw [flow_two he v (by rw [hE,lie_zero]),hE,add_zero,
    flow_two hy v (by rw [hY,lie_zero]),hY,add_zero]

/-- The construction needs no choice of an ordering of the commuting
rank-one subalgebras in its statement. -/
theorem simultaneous_cayley {ι : Type*} (T E F : ι → g)
    (ht : ∀ i, IsSl2Triple (T i) (E i) (F i))
    (he : ∀ i, IsNilpotent (ad ℂ g (E i))) (hf : ∀ i, IsNilpotent (ad ℂ g (F i)))
    (ha : ∀ i j, i ≠ j → ⁅E i,E j + F j⁆ = 0 ∧ ⁅F i,E j + F j⁆ = 0)
    (hb : ∀ i j, i ≠ j → ⁅E i,T j⁆ = 0 ∧ ⁅F i,T j⁆ = 0)
    (s : Finset ι) :
    ∃ U : g ≃ₗ⁅ℂ⁆ g, FixesCenter U ∧ (∀ j ∈ s, U (E j+F j) = T j) ∧
      ∀ v : g, (∀ j ∈ s, ⁅E j,v⁆ = 0 ∧ ⁅F j,v⁆ = 0) → U v = v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨LieEquiv.refl,FixesCenter.refl,by simp,fun _ _ ↦ rfl⟩
  | @insert i s hi ih =>
    obtain ⟨U,hU,hUT,hUv⟩ := ih
    obtain ⟨V,hV,hVT,hVv⟩ := cayley_of_sl2 (ht i) (he i) (hf i)
    refine ⟨U.trans V,hU.trans hV,?_,?_⟩
    · intro j hj
      change V (U (E j + F j)) = T j
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [hUv _ (fun k hk ↦ ha k _ (by rintro rfl; contradiction)),hVT]
      have h := hb i j (by rintro rfl; contradiction)
      rw [hUT _ hj,hVv _ h.1 h.2]
    intro v hv
    have h := hv i (Finset.mem_insert_self _ _)
    change V (U v) = v
    rw [hUv _ (fun k hk ↦ hv k (Finset.mem_insert_of_mem hk)),hVv _ h.1 h.2]

end ClassicalFPP.InnerConjugacy
