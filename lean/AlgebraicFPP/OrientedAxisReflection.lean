import SharedGK.Modules.Basic
import AlgebraicFPP.OrientedRetainedSeries
import AlgebraicFPP.OrientedFrameAction
import AlgebraicFPP.CompactCentralPoint

noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra Module
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
variable {A B g₀ l : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)

variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)

open SectionFour SectionFive

namespace IntegralDatum

variable {R : IntegralDatum} {I : Finset (Fin R.f)}
    (E : R.SplitCoordinates a) (K : ABPTV.CompactRealization A)

/-- For even dimension one uses an implementing compact element.
In odd dimensions one needs a reflection on an unpaired axis, or
on a line of exponent zero. The hypotheses involve the initial
inducing data alone. -/
theorem symmetry_of_initial_axes [PreconnectedSpace K.K]
    (D : SplitAxes N S E)
    (hi : Function.Injective D.incl)
    (hp : ∀ y, D.incl y ∈ P.p)
    (hreal : ∀ y, complexificationConjugation g₀ (D.incl y) ∈ LinearMap.range D.incl)
    (hin : (R.c + R.d) % 2 = 0 ∨ R.c % 2 = 0 →
      ∃ k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ),
        ∀ x, atPoint k.ofConv P.adjoint x = complexificationLieEquiv P.theta x)
    (hout : (R.c + R.d) % 2 = 1 ∧ R.c % 2 = 1 →
      ∀ b : R.LargeAxis, (∀ j, b ≠ .inl (R.plusAxis j) ∧ b ≠ .inl (R.minusAxis j)) →
      (∀ i, b = .inl (R.realAxis i) → R.x i = 0) →
      ∃ (k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
        (j : N.parabolicData.parabolic ≃ₗ⁅ℂ⁆ N.parabolicData.parabolic)
        (u : (B →ₐ[ℂ] ℂ) ≃ (B →ₐ[ℂ] ℂ)) (T : Z.V ≃ₗ[ℂ] Z.V),
        (∀ x, atPoint k.ofConv P.adjoint ((complexificationLieEquiv P.theta) x.val) = (j x).val) ∧
        (∀ q, k * WithConv.toConv (q.comp N.parabolicData.compact.coordinate.toAlgHom) =
          WithConv.toConv ((u q).comp N.parabolicData.compact.coordinate.toAlgHom) * k) ∧
        (∀ x z, T (Z.action (N.parabolicData.projection (j x)) z) =
          Z.action (N.parabolicData.projection x) (T z)) ∧
        (∀ q z, T (atPoint (u q) Z.coaction z) = atPoint q Z.coaction (T z)) ∧
        (∀ x, N.parabolicData.projection (j x) = 0 ↔ N.parabolicData.projection x = 0) ∧
        ∀ i, atPoint k.ofConv P.adjoint (D.incl (E.symm (Pi.single i 1))) =
          - ((Sum.elim (fun r ↦ if b = Sum.inl (R.realAxis r) then (-1 : ℂ) else 1)
            (fun _ ↦ (1 : ℂ)) i) • D.incl (E.symm (Pi.single i 1))))
    (hI : R.Admissible I) :
    FrameSymmetry N Z S (R.parameterAt E R.x) (R.lineDirection E I) := by
  by_cases ht : (R.c + R.d) % 2 = 0 ∨ R.c % 2 = 0
  · obtain ⟨k,hk⟩ := hin ht
    obtain ⟨a,ha,hθ⟩ := SectionSeven.inner_of_adjoint (P := P) ρP.separates
      (connected_coordinates K.complexPoints K.separating K.regular) k hk
    exact .inner a ha hθ
  have ho : (R.c + R.d) % 2 = 1 ∧ R.c % 2 = 1 := by omega
  obtain ⟨c⟩ := hI.cartan_signs
  obtain ⟨b,hb⟩ := c.outer ho
  have hf (j) : b ≠ .inl (R.plusAxis j) ∧ b ≠ .inl (R.minusAxis j) := by
    have hm := c.plane j
    constructor
    · intro h
      have hz := hm.1
      rw [hb, if_pos h.symm] at hz
      norm_num at hz
    intro h
    have hz := hm.2
    rw [hb, if_pos h.symm] at hz
    norm_num at hz
  have hz (i) (h : b = .inl (R.realAxis i)) : R.x i = 0 := by
    have he := c.fixes_line i 0
    rw [hb,if_pos h.symm,lineAt_zero] at he
    linarith
  obtain ⟨k,j,u,T,hj,hu,ht,hk,hker,hact⟩ := hout ho b hf hz
  refine frame_of_axis_action N Z S E c D hi hp hreal k j hj u hu T ht hk hker ?_
  intro i
  rw [hact]
  cases i with
  | inl i => simp [CartanSigns.scalarSign,hb,eq_comm]
  | inr j => rfl

end IntegralDatum
end ClassicalFPP.SectionSix
