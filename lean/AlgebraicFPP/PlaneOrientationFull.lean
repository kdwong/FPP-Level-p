import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOrientationNormalized
import AlgebraicFPP.PlaneFullBlock
import AlgebraicFPP.PlaneParityCriterion

/-! Schur's lemma and orientation on a general algebraic pair. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open ParityTensor Representation Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]

variable {K : Type} [Group K] (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hk : SeparatingPointFamily fun a ↦ (κ a).ofConv)
    {X : Representations.{0} P} {U : End ℂ X.V}
    {a : (A →ₐ[ℂ] ℂ) → ℂ} (hU : Orientation.Signed X a U)
    {ψ : K →* ℤˣ} (he : ∀ k, a (κ k).ofConv = signValue (ψ k))

def Orientation.Signed.atCompact (hU : Orientation.Signed X a U)
    (he : ∀ k, a (κ k).ofConv = signValue (ψ k)) :
    Orientation ψ ((pointRepresentation X.coaction).comp κ) :=
  ⟨U,LinearMap.ext hU.square,fun k v ↦ (hU.compact (κ k).ofConv v).trans (by rw [he];rfl)⟩

include hk in
theorem scalar_of_finite (hX : X.IsIrreducible) (hf : FiniteTypeMultiplicities X.coaction) :
    ScalarEndomorphisms ((pointRepresentation X.coaction).comp κ) X.action := by
  let _ := X.coaction
  let _ := hX.1
  obtain ⟨x,hx⟩ := exists_ne (0 : X.V)
  obtain ⟨L,hL,hv⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := ℂ) (C := A) x
  let _ : FiniteDimensional ℂ ↥L := hL
  let _ := L.instComodule
  let _ := finite_hom_finite_source X.coaction hf L L.instComodule
  let τ : Representation ℂ K ↥L := (pointRepresentation L.instComodule).comp κ
  let σ : Representation ℂ K X.V := (pointRepresentation X.coaction).comp κ
  let e := restrictionHomEquiv κ hk L.instComodule X.coaction
  have hn : L.subtype ≠ 0 := by
    intro h
    let v : L := ⟨x,hv⟩
    apply hx
    change L.subtype v = 0
    rw [h];rfl
  let _ : FiniteDimensional ℂ (τ.IntertwiningMap σ) := Module.Finite.equiv e
  let _ : Nontrivial (τ.IntertwiningMap σ) := ⟨e L.subtype,0,
    fun h ↦ hn (e.injective (h.trans (map_zero e).symm))⟩
  exact (joint_of_irreducible κ hk X hX).scalar τ

include hk in
theorem Orientation.Signed.full (hX : X.IsIrreducible) (hf : FiniteTypeMultiplicities X.coaction)
    {r : K} (R : Reflection ψ r) :
    ParityTensor.Full (hU.atCompact κ he) X.action := by
  refine ⟨joint_of_irreducible κ hk X hX,scalar_of_finite κ hk hX hf,hU.lie,r,R,?_⟩
  let σ := (pointRepresentation X.coaction).comp κ
  intro Y
  refine ⟨atPoint (κ r).ofConv P.adjoint Y, fun v ↦ ?_⟩
  have h : σ r (X.action Y (σ r v)) =
      X.action (atPoint (κ r).ofConv P.adjoint Y) (σ r (σ r v)) :=
    X.atPoint_action (κ r).ofConv Y (σ r v)
  rw [R.twice] at h
  have h' := congrArg (σ r) h
  rw [R.twice] at h'
  exact h'

#print axioms Orientation.Signed.full
end ClassicalFPP.SectionSeven
