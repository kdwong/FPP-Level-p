import AlgebraicFPP.SpinPlaneExchange

/-! All choices of half-integral signs occur on the full spin tensor.
An exchange of one sign changes only the corresponding spin row. -/

noncomputable section
open Module Representation CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}

open LieAlgebra Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V)
open RealFrame
variable {W : Type} [AddCommGroup W] [Module ℂ W]
  (G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ W)
  (ε δ : ℂ)
variable {I : Type} (p : I → SpinPlanes n c)
local notation "A₀" e:max d:max i:max => dualCartanPlane F G e d (p i)

def SeparatePlanes (p : I → SpinPlanes n c) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → planeStart (p i) ≠ planeStart (p j) ∧ planeStart (p i) ≠ planeEnd (p j)

def RealizesSigns (a : I → ℂ) : Prop :=
  ∃ l : Dual ℂ (spinTensorSpace F G ε δ), l ≠ 0 ∧
    ∀ i, (A₀ ε δ i) l = a i • l

theorem RealizesSigns.reverse {F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V}
    {G : CliffordAlgebra (form (Fin c)) →ₐ[ℂ] End ℂ W}
    {ε δ : ℂ} {p : I → SpinPlanes n c} {a b : I → ℂ}
    (h : RealizesSigns F G ε δ p a) (hs : SeparatePlanes p) (i : I)
    (hi : b i = -a i) (hj : ∀ j, i ≠ j → b j = a j) :
    RealizesSigns F G (changeFirst ε (planeStart (p i)))
      (changeSecond δ (planeStart (p i))) p b := by
  obtain ⟨l,hl,he⟩ := h
  let f := dualExchange F G ε δ (planeStart (p i))
  refine ⟨f l, fun eq ↦ hl (f.injective (eq.trans (map_zero f).symm)),fun j ↦ ?_⟩
  dsimp only [f]
  by_cases h : i = j
  · subst j
    rw [dualExchange_reverses,he,map_smul,hi,neg_smul]
  rw [dualExchange_commutes F G ε δ (p j) (hs h).1 (hs h).2,he,map_smul,hj j h]

theorem realize_signs [Fintype I] (hs : SeparatePlanes p)
    (hc : ∀ e d i j, Commute (A₀ e d i) (A₀ e d j))
    (hn : Nontrivial (Dual ℂ (spinTensorSpace F G 1 1)))
    (a : I → ℂ) (ha : ∀ i, a i * a i = 1/4) :
    ∃ ε δ : ℂ, ε*ε = 1 ∧ δ*δ = 1 ∧ RealizesSigns F G ε δ p a := by
  letI := hn
  have step (s : Finset I) : ∃ e d : ℂ, e*e = 1 ∧ d*d = 1 ∧
      ∃ l : Dual ℂ (spinTensorSpace F G e d), l ≠ 0 ∧
        ∀ i ∈ s, (A₀ e d i) l = a i • l := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨l,hl⟩ := exists_ne (0 : Dual ℂ (spinTensorSpace F G 1 1))
      exact ⟨1,1,one_mul _,one_mul _,l,hl,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨e,d,he,hd,l,hl,h⟩ := ih
      let y := (A₀ e d i) l + a i • l
      by_cases hzero : y = 0
      · let k := planeStart (p i)
        let f := dualExchange F G e d k
        refine ⟨changeFirst e k,changeSecond d k,?_,?_,f l,
          fun eq ↦ hl (f.injective (eq.trans (map_zero f).symm)),?_⟩
        · cases k <;> simp [changeFirst,he]
        · cases k <;> simp [changeSecond,hd]
        have ho : (A₀ e d i) l = -(a i • l) := eq_neg_of_add_eq_zero_left hzero
        intro j hj
        dsimp only [f,k]
        rcases Finset.mem_insert.mp hj with rfl | hm
        · rw [dualExchange_reverses,ho,map_neg,map_smul,neg_neg]
        have hij : i ≠ j := fun e ↦ hi (e.symm ▸ hm)
        rw [dualExchange_commutes F G e d (p j) (hs hij).1 (hs hij).2,h j hm,map_smul]
      refine ⟨e,d,he,hd,y,hzero,?_⟩
      intro j hj
      dsimp only [y]
      rcases Finset.mem_insert.mp hj with rfl | hm
      · rw [map_add,dualCartanPlane_square,map_smul,smul_add,smul_smul,ha,add_comm]
      have hcomm := LinearMap.congr_fun (hc e d j i).eq l
      rw [End.mul_apply,End.mul_apply] at hcomm
      rw [map_add,hcomm,h j hm,map_smul,map_smul,h j hm,smul_add,smul_comm (a i)]
  obtain ⟨e,d,he,hd,l,hl,h⟩ := step Finset.univ
  exact ⟨e,d,he,hd,l,hl,fun i ↦ h i (Finset.mem_univ _)⟩

end ClassicalFPP.SectionSeven.Axes
