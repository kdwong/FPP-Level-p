import AlgebraicFPP.RationalLieComplement

/-! Lifting an infinitesimally fixed class inside a prescribed invariant subspace. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule
variable {A V : Type} [CommRing A] [HopfAlgebra ℂ A] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)] [c : TauCeti.Comodule ℂ A V]
  (hA : AlgebraicPointsSeparate A) (hred : IsLinearlyReductive.{0} A)
  (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
local notation "ρ" => RationalComodule.lieAction (B := A) V

include hA hred hconn in
theorem lie_fixed_lift (F S : Submodule ℂ V)
    (hF : ∀ (D : AlgebraicGroupLieAlgebra ℂ A) v, v ∈ F → ρ D v ∈ F)
    (hS : ∀ (D : AlgebraicGroupLieAlgebra ℂ A) v, v ∈ S → ρ D v ∈ S)
    (y : V) (hy : y ∈ F) (he : ∀ D : AlgebraicGroupLieAlgebra ℂ A, ρ D y ∈ S) :
    ∃ z ∈ F, y-z ∈ S ∧ ∀ D : AlgebraicGroupLieAlgebra ℂ A, ρ D z = 0 := by
  obtain ⟨T,hT,hT'⟩ := lie_stable_complement hA hred hconn (F ⊓ S)
    (fun D v hv ↦ ⟨hF D v hv.1,hS D v hv.2⟩)
  have hm : y ∈ (F ⊓ S) ⊔ T := by rw [hT.sup_eq_top]; trivial
  obtain ⟨a,ha,z,hz,rfl⟩ := Submodule.mem_sup.mp hm
  have hzF : z ∈ F := by simpa only [add_sub_cancel_left] using F.sub_mem hy ha.1
  refine ⟨z,hzF,by rw [add_sub_cancel_right]; exact ha.2,?_⟩
  intro D
  have hzS : ρ D z ∈ S := by
    have h := S.sub_mem (he D) (hS D a ha.2)
    rwa [map_add,add_sub_cancel_left] at h
  have hv : ρ D z ∈ (F ⊓ S) ⊓ T := ⟨⟨hF D _ hzF,hzS⟩,hT' D _ hz⟩
  rwa [hT.inf_eq_bot,Submodule.mem_bot] at hv

end ClassicalFPP.ABPTV
