import AlgebraicFPP.CompactTangentRetraction
import AlgebraicFPP.CoverLieEquivalence
import ClassicalFPP.SelectedSubquotientExactSequence

/-! Reduction of a subquotient to a single central grading. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {X Y : Representations.{0} P}

/-- Passing to the quotient on which a central compact direction has
a prescribed scalar preserves every subquotient with this scalar.
The ambient representation need not carry a central character. -/
theorem central_tangent_quotient
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
    (hc : ∀ z : A, z*z = z → z = 0 ∨ z = 1) (hred : IsLinearlyReductive.{0} A)
    (t : AlgebraicGroupLieAlgebra ℂ A) (a : g) (ha : P.inclusion t = a)
    (hz : ∀ x : g, ⁅a,x⁆ = 0) (s : ℂ)
    (hX : ∀ v, X.action a v = s • v) (hs : Representations.IsSubquotient X Y) :
    ∃ (V : Representations.{0} P) (p : Y ⟶ V), Function.Surjective (linearMap p) ∧
      (∀ v, V.action a v = s • v) ∧ Representations.IsSubquotient X V := by
  let f : Module.End ℂ Y.V := Y.action a - s • LinearMap.id
  have hf (x v) : f (Y.action x v) = Y.action x (f v) := by
    have h := Y.action.map_lie a x
    rw [hz,map_zero,Ring.lie_def,eq_comm,sub_eq_zero] at h
    change Y.action a (Y.action x v) - s • Y.action x v =
      Y.action x (Y.action a v - s • v)
    rw [map_sub,map_smul]
    exact congrArg (· - s • Y.action x v) (LinearMap.congr_fun h v)
  let u : Y ⟶ Y := ofMap f (intertwines_of_lie hc Y Y f hf)
  let V := (linearImage u).quotientGK
  let p : Y ⟶ V := cokernelProjection u
  have hp : Function.Surjective (linearMap p) := cokernelProjection_surjective u
  have ker : LinearMap.ker (linearMap p) = LinearMap.range f := ker_cokernelProjection u
  refine ⟨V,p,hp,?_,?_⟩
  · intro v
    obtain ⟨w,rfl⟩ := hp v
    have he : linearMap p (Y.action a w - s • w) = 0 :=
      LinearMap.mem_ker.mp (ker.symm ▸ (show f w ∈ LinearMap.range f from ⟨w,rfl⟩))
    have hp' : linearMap p (Y.action a w) = V.action a (linearMap p w) :=
      (morphism_intertwines p).1 a w
    rw [map_sub,map_smul,hp',sub_eq_zero] at he
    exact he
  obtain ⟨S,i,q,hi,hq⟩ := hs
  obtain ⟨r,hr,ht⟩ := tangent_retraction hred i hi
  have hr' (v) : r (Y.action a v) = S.action a (r v) := by rw [← ha,ht]
  let j := i ≫ p
  apply SectionThree.isPairSubquotient_of_quotient_vanishes_on_kernel j q hq
  apply hom_ext
  apply LinearMap.ext
  intro v
  let x := linearMap (kernelInclusion j) v
  have he : linearMap p (linearMap i x) = 0 :=
    LinearMap.congr_fun (congrArg linearMap (kernelInclusion_comp j)) v
  have hx : linearMap i x ∈ LinearMap.range f := by rw [← ker]; exact LinearMap.mem_ker.mpr he
  obtain ⟨w,hw⟩ := hx
  have e := congrArg r hw
  change r (Y.action a w - s • w) = r (linearMap i x) at e
  rw [map_sub,map_smul,hr',hr] at e
  change linearMap q x = 0
  have hq' : linearMap q (S.action a (r w)) = X.action a (linearMap q (r w)) :=
    (morphism_intertwines q).1 a (r w)
  rw [← e,map_sub,map_smul,hq',hX,sub_self]

end Representations

end ClassicalFPP
