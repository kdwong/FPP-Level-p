import SharedGK.Modules.Basic
import AlgebraicFPP.SpinRotationSpectrum
import AlgebraicFPP.SpinSimultaneous

/-! Passage from the spin rotations to the infinitesimal angular action of a rational compact representation. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 780000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven.Axes
open Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups
  ClassicalFPP.CompactFactor ClassicalFPP.RationalComodule
variable {n c : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
local notation "Pl" m:max => {ij : Fin m × Fin m // ij.1 ≠ ij.2}
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  (D : SpinPlanes n c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
  (a : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V)

def angularGenerator (p : Pl n) (q : Pl c) : End ℂ V :=
  simultaneousGenerator (fun i ↦ infinitesimal a (D i)) p q

theorem angularGenerator_apply (p : Pl n) (q : Pl c) (v : V) :
    angularGenerator D a p q v = Complex.I •
      (infinitesimal a (D (.inl p)) v + infinitesimal a (D (.inr q)) v) := rfl

theorem DualPlaneType.differential
    {D : SpinPlanes n c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)}
    {a : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V} {σ : Representation ℂ (spinProduct n c) W}
    {T : SpinPlanes n c → End ℂ W} (h : DualPlaneType D a σ) (ht : PlaneDerivative σ T) :
    ∃ e : W ≃ₗ[ℂ] Dual ℂ V, ∀ (i : SpinPlanes n c) (x : W),
      e (T i x) = (-(infinitesimal a (D i)).dualMap) (e x) := by
  obtain ⟨e,he⟩ := h
  have hv (i : SpinPlanes n c) (x : W) :
      e (T i x) = (-(infinitesimal a (D i)).dualMap) (e x) := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro l
    rw [map_sub,sub_eq_zero]
    exact (((ht i x).linear e.toLinearMap) l).unique (he i x l)
  exact ⟨e,hv⟩

theorem DualPlaneType.spectrum
    {D : SpinPlanes n c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)}
    {a : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V} {σ : Representation ℂ (spinProduct n c) W}
    {T : SpinPlanes n c → End ℂ W} (h : DualPlaneType D a σ) (ht : PlaneDerivative σ T)
    {p : Pl n} {q : Pl c} {P : ℂ → Prop}
    (hs : EigenSpanning (simultaneousGenerator T p q) P) :
    EigenSpanning (-(angularGenerator D a p q).dualMap) P := by
  obtain ⟨e,hv⟩ := h.differential ht
  refine hs.transport e ?_
  intro x
  apply LinearMap.ext
  intro v
  change -(e x (angularGenerator D a p q v)) =
    e (Complex.I • (T (.inl p) x + T (.inr q) x)) v
  rw [angularGenerator_apply,map_smul,map_add,map_smul,map_add,hv,hv]
  change -(Complex.I • ((e x) _ + (e x) _)) =
    Complex.I • (-((e x) _) + -((e x) _))
  simp only [smul_add,smul_neg]
  abel

end ClassicalFPP.SectionSeven.Axes
