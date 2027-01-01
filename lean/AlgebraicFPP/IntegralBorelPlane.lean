import SharedGK.Modules.Basic
import AlgebraicFPP.DiscretePlaneExtremal
import AlgebraicFPP.PlaneOrientedCartan
import ClassicalFPP.OrientedSl2Root
import ClassicalFPP.SectionFourOrdinaryPlaneCartanFunctional

/-! A chamber adapted to the ordinary parabolic and to the positive strings
of the discrete series. -/

noncomputable section
open LieAlgebra LieModule Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 3100
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionFour.RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

namespace DiscreteBorel

local notation "B" => TauCeti.basisOfIsSl2Triple plane_sl2 plane_sl2_spans

def diagonal : Dual ℂ planeLie := (B).coord 2

private theorem weights (X : planeLie) (z : ℂ) (he : ⁅planeH,X⁆ = z • X) :
    ((B).coord 0 X = 0 ∨ z = 2) ∧ ((B).coord 1 X = 0 ∨ z = -2) ∧
      ((B).coord 2 X = 0 ∨ z = 0) := by
  have hmem : X ∈ plane_sl2.toLieSubalgebra ℂ := by rw [plane_sl2_spans]; trivial
  obtain ⟨a,d,c,hX⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hmem
  rw [plane_sl2.lie_e_f] at hX
  rw [hX,lie_add,lie_add,lie_smul,lie_smul,lie_smul,
    plane_sl2.lie_h_e_smul ℂ,plane_sl2.lie_lie_smul_f ℂ,lie_self] at he
  let b := (B)
  have hE : b 0 = planeE := TauCeti.basisOfIsSl2Triple_zero plane_sl2 plane_sl2_spans
  have hF : b 1 = planeF := TauCeti.basisOfIsSl2Triple_one plane_sl2 plane_sl2_spans
  have hH : b 2 = planeH := TauCeti.basisOfIsSl2Triple_two plane_sl2 plane_sl2_spans
  rw [←hE,←hF,←hH] at he hX
  have ha : a * 2 = z * a := by
    simpa [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply] using congrArg (b.coord 0) he
  have hb : -(d * 2) = z * d := by
    simpa [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply] using congrArg (b.coord 1) he
  have hc : z * c = 0 := by
    simpa [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply] using (congrArg (b.coord 2) he).symm
  have ha' : a = 0 ∨ z = 2 := (mul_eq_zero.mp (show a * (z-2) = 0 by
    linear_combination -ha)).imp_right sub_eq_zero.mp
  have hd' : d = 0 ∨ z = -2 := (mul_eq_zero.mp (show d * (z- -2) = 0 by
    linear_combination -hb)).imp_right sub_eq_zero.mp
  have hc' := (mul_eq_zero.mp hc).symm
  change (b.coord 0 X = 0 ∨ z = 2) ∧ (b.coord 1 X = 0 ∨ z = -2) ∧ (b.coord 2 X = 0 ∨ z = 0)
  simpa [hX,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply] using And.intro ha' (And.intro hd' hc')

theorem diagonal_of_commute (X : planeLie) (h : ⁅planeH,X⁆ = 0) :
    X = diagonal X • planeH := by
  have hw := weights X 0 (by rw [h,zero_smul])
  have ha := hw.1.resolve_right (by norm_num)
  have hb := hw.2.1.resolve_right (by norm_num)
  have he : (B) 2 = planeH := TauCeti.basisOfIsSl2Triple_two plane_sl2 plane_sl2_spans
  have hx := (B).sum_repr X
  rw [Fin.sum_univ_three,he,show (B).repr X 0 = 0 from ha,show (B).repr X 1 = 0 from hb,
    zero_smul,zero_smul,zero_add,zero_add] at hx
  exact hx.symm

theorem raising_of_nonnegative (X : planeLie) (z : ℂ) (hz : 0 ≤ z.re)
    (h : ⁅planeH,X⁆ = z • X)
    (a w : ℂ) (hw : 0 < w.re) (he : ⁅a • planeH,X⁆ = w • X) :
    ∃ t : ℂ, X = t • planeE := by
  by_cases hX : X = 0
  · exact ⟨0,by rw [hX,zero_smul]⟩
  have hn : z ≠ 0 := by
    intro h₀
    rw [smul_lie,h,h₀,zero_smul,smul_zero] at he
    exact hX ((smul_eq_zero.mp he.symm).resolve_left (by intro e; simp [e] at hw))
  have ha := weights X z h
  have hb := ha.2.1.resolve_right (by intro e; norm_num [e] at hz)
  have hc := ha.2.2.resolve_right hn
  have hx := (B).sum_repr X
  rw [Fin.sum_univ_three,show (B) 0 = planeE from TauCeti.basisOfIsSl2Triple_zero _ _,
    show (B).repr X 1 = 0 from hb,show (B).repr X 2 = 0 from hc,
    zero_smul,zero_smul,add_zero,add_zero] at hx
  exact ⟨_,hx.symm⟩

#print axioms diagonal_of_commute
#print axioms raising_of_nonnegative
end DiscreteBorel
end ClassicalFPP.OrdinaryGrading
