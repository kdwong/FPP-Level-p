import AlgebraicFPP.RegularRestrictedDirections
import SharedGK.Modules.Basic
import AlgebraicFPP.FundamentalCentralizer
import AlgebraicFPP.CompatibleCartan

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactWeightData
open SectionSix CompactFactor
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  (D : CompactWeightData P)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
local notation "θ" => complexificationLieEquiv P.theta

variable (C : PositiveCartan (ℂ ⊗[ℝ] g)) (h : ∀ T : D.h, T.val.val ∈ C.h)
local notation "j" => D.includeInCartan C h

/-- On a fundamental Cartan no root has zero restriction to the
compact part. A vector of such a root would lie in the Cartan itself. -/
theorem fundamental_restriction_ne (he : C.h = D.fundamentalCentralizer)
    (a : C.h.root) : (C.rootSystem.root a).comp (j) ≠ 0 := by
  intro ha
  obtain ⟨X,hX,hne⟩ := a.val.exists_ne_zero
  have hx : X ∈ C.h := by
    rw [he]
    intro T
    change ⁅j T,X⁆ = 0
    rw [IsKilling.lie_eq_smul_of_mem_rootSpace hX]
    have hz : a.val (j T) = 0 := DFunLike.congr_fun ha T
    rw [hz,zero_smul]
  apply C.h.isNonZero_coe_root a
  funext S
  have hz := lie_eq_zero_of_mem_abelian_subalgebra C.h S.property hx
  change ⁅S,X⁆ = 0 at hz
  rw [IsKilling.lie_eq_smul_of_mem_rootSpace hX] at hz
  exact (smul_eq_zero.mp hz).resolve_right hne

theorem regular_fundamental_element (he : C.h = D.fundamentalCentralizer) :
    ∃ T : D.h,
      (∀ a : C.h.root, (a.val (j T)).re ≠ 0) ∧
      ∀ a : D.h.root, 0 < (a.val T).re ↔ 0 < (a.val D.positiveElement).re := by
  let L : D.h.root ⊕ C.h.root → Module.Dual ℂ D.h :=
    Sum.elim (fun a ↦ a.val.toLinear) (fun a ↦ (C.rootSystem.root a).comp (j))
  have hn (i) : L i ≠ 0 := by
    rcases i with a|a
    · intro hz
      have hz' : a.val D.positiveElement = 0 := DFunLike.congr_fun hz _
      exact D.regular a (congrArg Complex.re hz')
    · exact D.fundamental_restriction_ne C h he a
  obtain ⟨T,hT,hp⟩ := regular_preserving_signs L hn D.positiveElement
  exact ⟨T,fun a ↦ hT (.inr a),fun a ↦ hp (.inl a) (D.regular a)⟩

end ClassicalFPP.CompactWeightData
