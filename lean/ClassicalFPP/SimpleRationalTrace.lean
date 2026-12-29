import SharedGK.Modules.Basic
import ClassicalFPP.PointRepresentation
import Mathlib.LinearAlgebra.Trace

noncomputable section

open TauCeti.Comodule

namespace ClassicalFPP.RationalComodule

variable {B V W : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W]
  [c : TauCeti.Comodule ℂ B V] [d : TauCeti.Comodule ℂ B W]

/-- Schur's scalar is the trace divided by the dimension of the original simple module. -/
theorem simple_endomorphism_eq_trace_smul
    (hB : AlgebraicPointsSeparate B)
    (hs : Nontrivial V ∧ ∀ S : TauCeti.Subcomodule ℂ B V, S = ⊥ ∨ S = ⊤)
    (f : Hom ℂ B V V) :
    f.toLinearMap = (LinearMap.trace ℂ V f.toLinearMap /
      (Module.finrank ℂ V : ℂ)) • LinearMap.id := by
  letI : Nontrivial V := hs.1
  obtain ⟨a, ha⟩ := simple_endomorphism_scalar hB c hs f
  have hn : (Module.finrank ℂ V : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Module.finrank_pos (R := ℂ) (M := V)))
  simp only [ha, map_smul, LinearMap.trace_id, smul_eq_mul, mul_div_cancel_right₀ a hn]

/-- The original coefficient pairing on two copies of a simple rational type
is its adjoint-composition trace times the original reference pairing. -/
theorem simple_multiplicity_pairing_eq_trace
    (hB : AlgebraicPointsSeparate B)
    (hs : Nontrivial V ∧ ∀ S : TauCeti.Subcomodule ℂ B V, S = ⊥ ∨ S = ⊤)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (K : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (F G : Hom ℂ B V W) (A : Hom ℂ B W V)
    (hadj : ∀ v w, H v (A.toLinearMap w) = K (F.toLinearMap v) w)
    (v w : V) :
    K (F.toLinearMap v) (G.toLinearMap w) =
      (LinearMap.trace ℂ V (A.toLinearMap.comp G.toLinearMap) /
        (Module.finrank ℂ V : ℂ)) * H v w := by
  have h := simple_endomorphism_eq_trace_smul hB hs (A.comp G)
  have hw := LinearMap.congr_fun h w
  calc
    K (F.toLinearMap v) (G.toLinearMap w) = H v (A.toLinearMap (G.toLinearMap w)) :=
      (hadj v (G.toLinearMap w)).symm
    _ = H v ((LinearMap.trace ℂ V (A.toLinearMap.comp G.toLinearMap) /
        (Module.finrank ℂ V : ℂ)) • w) := congrArg (H v) hw
    _ = _ := map_smul (H v) _ w

end ClassicalFPP.RationalComodule

