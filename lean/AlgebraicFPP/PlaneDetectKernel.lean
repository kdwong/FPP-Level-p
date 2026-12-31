import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneToralKernel
import AlgebraicFPP.CompactKernelScalars
import AlgebraicFPP.CompactPointSeparation

/-! A regular subgroup detects the kernel of a locally injective map of connected groups. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 490000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.InvariantDifferentials
open RationalComodule TauCeti.Comodule WithConv CompactFactor SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionFour

variable {A₀ B C : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀))]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
local notation "A" => ℂ ⊗[ℝ] A₀
variable (hs : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
  (hc : ∀ a : ℂ ⊗[ℝ] A₀, a*a = a → a = 0 ∨ a = 1)
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (r : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B) (hr : Regular r) (hb : AlgebraicPointsSeparate B)
  (hB : IsLinearlyReductive.{0} B)
  (w : C →ₐc[ℂ] (ℂ ⊗[ℝ] A₀)) (hw : Function.Surjective (r.comp w))


include hs hc ha hr hb hB hw in
theorem kernel_detected {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ (A) V)
    (hd : letI := c; Function.Injective (lieAction (B := A) V))
    (p : WithConv ((A) →ₐ[ℂ] ℂ))
    (hp : pointRepresentation c p = 1)
    (hw₀ : p.ofConv.comp w.toAlgHom = (1 : WithConv (C →ₐ[ℂ] ℂ)).ofConv) : p = 1 := by
  have hh := conjugate_eq_of_point_kernel c hd p hp
  apply point_one_of_compact_types ha
  intro δ x
  letI : Nontrivial (Fin δ.dim → ℂ) := δ.simple.1
  obtain ⟨z,hz⟩ := scalar_of_conjugate_eq hs hc p hh δ.action δ.simple
  rw [hz,kernel_scalar_eq_one hs hc r hr hb hB w hw hw₀ δ.action hz,one_smul]

#print axioms kernel_detected
end ClassicalFPP.ABPTV.InvariantDifferentials
