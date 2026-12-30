import AlgebraicFPP.QuaternionicAngular
import ClassicalFPP.SectionNineAngularPermutation
import AlgebraicFPP.PairedExponents
import AlgebraicFPP.TypeARealParameters

/-! Coordinates on a quaternionic block. The angular matching and the
matching supplied by Hermitian duality need not coincide. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

variable {μ : Fin n → ℕ} {u : Fin n → ℝ}

theorem reorder_minus (h : SymmetricExponents μ u)
    (q : Equiv.Perm (Fin n)) (hq : ∀ i, μ (q i) = μ i) :
    (quaternionicLists h).data.WithinLists (Equiv.sumCongr (Equiv.refl (Fin n)) q) := by
  let S := quaternionicLists h
  intro k b i
  let l := (S.ordered k).index i
  cases b
  · let m : {j // μ j = k.val} := ⟨q l.val, (hq _).trans l.property⟩
    refine ⟨(S.ordered k).index.symm m, ?_⟩
    change Sum.inr (q l.val) = Sum.inr ((S.ordered k).index ((S.ordered k).index.symm m)).val
    rw [Equiv.apply_symm_apply]
  · exact ⟨i,rfl⟩

/-- The two matchings determine the parameter of the original semisimple
Lie algebra. This also applies to the zero block with angular difference one. -/
theorem angular_of_matchings (hD : D.HasKillingNorm)
    {ξ : Module.Dual ℂ C.fullCartan.h} {v : J → ℝ}
    (hv : C.fullCoordinates.IsDiagonalParameter ξ v)
    (q r : Equiv.Perm (Fin n)) (hq : ∀ i, μ (q i) = μ i) (hr : ∀ i, μ (r i) = μ i)
    (hd : ∀ i, v (.inl i) - v (.inr (q i)) = (μ i : ℝ) + 1)
    (hh : ∀ i j, v (.inl i) - v (.inl j) = v (.inr (r j)) - v (.inr (r i))) :
    ∃ u, ∃ h : SymmetricExponents μ u,
      ∃ F : Angular P C.fullCartan (quaternionicLists h).data,
        F.H₀ = C.grading μ ∧ F.parameter = ξ := by
  obtain ⟨w,hw,c,hp,hn⟩ := paired_exponents (x := fun i ↦ v (.inl i))
    (y := fun i ↦ v (.inr i)) (fun k : ℕ ↦ (k : ℝ) + 1) q r hq hr hd hh
  let σ : Equiv.Perm (J) := Equiv.sumCongr (Equiv.refl (Fin n)) q
  have hs : (quaternionicLists hw).data.WithinLists σ := reorder_minus hw q hq
  have he (i : J) : v (σ i) = quaternionicSpectrum μ w i + c := by
    cases i with
    | inl i => exact hp i
    | inr i => exact hn i
  let F := C.angular hD hw
  refine ⟨w,hw,F.reorder hs,rfl,F.reordered_parameter hs ξ ?_⟩
  intro α i j hij hα
  rw [hv α _ _ (σ.injective.ne hij) hα,he,he,Complex.ofReal_add,Complex.ofReal_add,
    add_sub_add_right_eq_sub]
  rfl


end Matrices
end TypeC
end ClassicalFPP.SectionNine
