import ClassicalFPP.PointRepresentation
import ClassicalFPP.PairCoordinateTransport

/-! A compact conjugation intertwines the two restrictions of every rational representation. -/
noncomputable section
open WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 530000
namespace ClassicalFPP.RationalComodule

variable {B C V G : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup V] [Module ℂ V]
local notation "Pt[" A "]" => WithConv (A →ₐ[ℂ] ℂ)

theorem conjugate_corestriction (r : B →ₐc[ℂ] C)
    (d : TauCeti.Comodule ℂ B V) (p : Pt[B]) (x y : G → C →ₐ[ℂ] ℂ)
    (h : ∀ g, p * toConv ((x g).comp r.toAlgHom) = toConv ((y g).comp r.toAlgHom) * p) :
    let c := corestrictRationalComodule r.toCoalgHom d
    ∃ E : V ≃ₗ[ℂ] V, ∀ g v, E (atPoint (x g) c v) = atPoint (y g) c (E v) := by
  let ρ := pointRepresentation d
  let E : V ≃ₗ[ℂ] V :=
    { toLinearMap := ρ p
      invFun := ρ p⁻¹
      left_inv := fun v ↦ by
        change (ρ p⁻¹ * ρ p) v = v
        rw [← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
      right_inv := fun v ↦ by
        change (ρ p * ρ p⁻¹) v = v
        rw [← map_mul,mul_inv_cancel,map_one,Module.End.one_apply] }
  intro c
  refine ⟨E,fun g v ↦ ?_⟩
  dsimp only [c]
  rw [SectionFour.pairCoordinate_corestrict_atPoint,SectionFour.pairCoordinate_corestrict_atPoint]
  have he := congrArg ρ (h g)
  rw [map_mul,map_mul] at he
  exact LinearMap.congr_fun he v

end ClassicalFPP.RationalComodule
