import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryRowProjection
import AlgebraicFPP.CharacterKernelRetraction
import AlgebraicFPP.DeterminantRow

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open Matrix TauCeti.GeneralLinear

open ABPTV
variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] {n : ℕ}
local notation "B" => ℂ ⊗[ℝ] A

/-- Multiplying one row by the inverse determinant gives a regular
retraction, provided this operation preserves the real compact group.
The induced equation on coordinate algebras holds over every complex
algebra, in particular over the dual numbers. -/
theorem determinant_row_retraction
    (K : CompactRealization A) (S : Subgroup (WithConv (A →ₐ[ℝ] ℝ)))
    (r : coordinateHopfAlgebra ℂ n →ₐ[ℂ] (B)) (hr : Function.Surjective r)
    (U : Matrix (Fin n) (Fin n) (B)) (hu : (genericMatrix ℂ n).map r = U)
    (i : Fin n) (z : B) (hz : z * U.det = 1)
    (hS : ∀ s, s ∈ S ↔ complexPoint A s.ofConv U.det = 1)
    (hreal : ∀ k : K.K, ∃ s : WithConv (A →ₐ[ℝ] ℝ),
      (rowScalar i z * U).map (K.complexPoints k).ofConv = U.map (complexPoint A s.ofConv))
    (hc : ∀ x : B, x*x = x → x = 0 ∨ x = 1) :
    restriction S U.det = 1 ∧
    (∀ x, restriction S x = 0 → ∃ a, x = (U.det - 1) * a) ∧
    (∀ e : ℂ ⊗[ℝ] realCoordinate S, e*e = e → e = 0 ∨ e = 1) := by
  have ht : (rowScalar i z * U).det = 1 := by rw [det_mul,rowScalar_det,hz]
  obtain ⟨f,hf⟩ := column_restriction r hr U hu (fun k ↦ (K.complexPoints k).ofConv)
    K.separating _ ht fun k ↦ by
      obtain ⟨s,hs⟩ := hreal k
      exact ⟨_,hs⟩
  refine character_retraction K S U.det f (fun s ↦ (hS _).mp s.property) ?_ ?_ hc
  · intro k
    obtain ⟨s,hs⟩ := hreal k
    have hsk : s ∈ S := by
      rw [hS,AlgHom.map_det,AlgHom.mapMatrix_apply,← hs,← AlgHom.mapMatrix_apply,
        ← AlgHom.map_det,ht,map_one]
    have he : (K.complexPoints k).ofConv.comp f = complexPoint A s.ofConv := by
      apply column_point_ext r hr U hu
      exact (congrArg (fun W : Matrix (Fin n) (Fin n) (B) ↦
        W.map (K.complexPoints k).ofConv) hf).trans hs
    exact ⟨⟨s,hsk⟩,fun x ↦ AlgHom.congr_fun he x⟩
  intro C _ _ v hv
  have hz' : v z = 1 := by
    have h := congrArg v hz
    rwa [map_mul,hv,mul_one,map_one] at h
  have he : v.comp f = v := by
    apply column_point_ext r hr U hu
    change (U.map f).map v = U.map v
    rw [hf,← AlgHom.mapMatrix_apply,map_mul,AlgHom.mapMatrix_apply,
      AlgHom.mapMatrix_apply,rowScalar_map,hz',rowScalar_one,one_mul]
  exact fun x ↦ AlgHom.congr_fun he x

end ClassicalFPP.CompactFactor
