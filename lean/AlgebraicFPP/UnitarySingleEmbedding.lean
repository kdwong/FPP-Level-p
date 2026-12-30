import AlgebraicFPP.FullInductionEmbedding
import AlgebraicFPP.Symplectic.BlockCoordinateProjection

/-! A single block has degree zero and ordinary evaluation is injective. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q

theorem single_parabolic (h : d.length = 1) : Q.parabolic = ⊤ := by
  haveI : Subsingleton (Fin d.length) := by rw [h]; infer_instance
  exact top_unique fun x _ ↦ (Q.parabolic_entries x).mpr fun i j hij ↦
    False.elim (hij.ne (Subsingleton.elim _ _))

theorem single_levi (h : d.length = 1) : Q.levi = ⊤ := by
  haveI : Subsingleton (Fin d.length) := by rw [h]; infer_instance
  exact top_unique fun x _ ↦ (Q.levi_entries x).mpr fun i j hij ↦
    False.elim (hij (Subsingleton.elim _ _))

theorem single_degree (h : d.length = 1) : d.inductionDegree = 0 := by
  haveI : Subsingleton (Fin d.length) := by rw [h]; infer_instance
  have hn (i j : Fin d.length) : ¬ i < j := fun e ↦ e.ne (Subsingleton.elim _ _)
  simp [UnitaryBlockDatum.inductionDegree,hn]

theorem single_restriction (h : d.length = 1) :
    Function.Injective Q.compactRestriction.coordinate := by
  haveI : Subsingleton (Fin d.length) := by rw [h]; infer_instance
  have hz : C.blockCompactIdeal d = ⊥ := by
    refine bot_unique (Ideal.span_le.mpr ?_)
    rintro _ ⟨i,j,hij,_⟩
    exact False.elim (hij (Subsingleton.elim _ _))
  have hz' := Q.restriction_kernel.trans hz
  intro u v he
  have hu : u - v ∈ RingHom.ker Q.restriction.toAlgHom.toRingHom := by
    change Q.restriction (u - v) = 0
    rw [map_sub,sub_eq_zero]
    exact he
  rw [hz'] at hu
  exact sub_eq_zero.mp hu

theorem single_projection (h : d.length = 1) (x : Q.levi) :
    Q.projection (LieSubalgebra.inclusion Q.levi_le x) = x := by
  haveI : Subsingleton (Fin d.length) := by rw [h]; infer_instance
  apply Subtype.ext
  apply C.lie.injective
  ext i j
  exact (Q.projection_entries (LieSubalgebra.inclusion Q.levi_le x) i j).trans
    (if_pos (Subsingleton.elim _ _))

theorem single_trace (h : d.length = 1) (x : Q.parabolic) :
    LinearMap.trace ℂ Q.radical (Q.radicalAction x) = 0 := by
  haveI : Subsingleton (Fin d.length) := by rw [h]; infer_instance
  haveI : Subsingleton Q.radical := by
    have hz (u : Q.radical) : u.val = 0 := by
      apply C.lie.injective
      rw [map_zero]
      ext i j
      exact (Q.radical_entries _).mp u.property i j
        (fun lt ↦ lt.ne (Subsingleton.elim _ _))
    exact ⟨fun u v ↦ Subtype.ext ((hz u).trans (hz v).symm)⟩
  rw [show Q.radicalAction x = 0 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _,map_zero]

theorem single_embedding (h : d.length = 1)
    {Z : Representations.{0} Q.leviPair} {Y : Representations.{0} P}
    (hY : Q.IsCohomologicallyInduced Z Y) :
    ∃ f : Y.V →ₗ[ℂ] Z.V, Function.Injective f ∧
      ∀ x : Q.levi, ∀ v, f (Y.action x.val v) = Z.action x (f v) := by
  obtain ⟨W,N,⟨e,he,_⟩,hN,hY⟩ := hY
  rw [single_degree h] at hY
  obtain ⟨u,hu,eu⟩ := full_induction_embedding Q.compactRestriction
    (Q.single_restriction h) (Q.single_parabolic h) hN hY
  refine ⟨e.symm.toLinearMap.comp u,e.symm.injective.comp hu,fun x v ↦ ?_⟩
  let x' := LieSubalgebra.inclusion Q.levi_le x
  change e.symm (u (Y.action x'.val v)) = Z.action x (e.symm (u v))
  rw [eu x']
  obtain ⟨w,hw⟩ := e.surjective (u v)
  rw [← hw,he,Q.single_projection h x,Q.single_trace h,zero_smul,add_zero,
    e.symm_apply_apply,e.symm_apply_apply]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
