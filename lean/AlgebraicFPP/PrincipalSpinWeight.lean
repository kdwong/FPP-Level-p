import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalMinimum
import AlgebraicFPP.SpinRetainedRanks
import AlgebraicFPP.SpinWeightDichotomy
import AlgebraicFPP.OrientedWeights

/-! A spin type at the zero content has minimal norm in every simple module in which it occurs. -/
noncomputable section
set_option Elab.async false
open ClassicalFPP.OrthogonalReflection
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2800
set_option maxHeartbeats 630000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

section
variable {a b ε δ : ℕ}
theorem zero_spin_entries {α : Weight a} {β : Weight b} (ha : Antitone α) (hb : Antitone β)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hz : ∀ i, SectionSeven.contents α β ε δ i = 0) :
    α = 0 ∧ β = 0 := by
  exact ⟨funext fun i ↦ ((spin_zero_iff (ε := ε) ha hb hδ i).mp (hz (.inl (.inl i)))).1,
    funext fun i ↦ ((spin_zero_iff (ε := δ) hb ha hε i).mp (hz (.inl (.inr i)))).1⟩

end

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))) [ρP : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin ε) (Fin a) (Fin δ) (Fin b) P)

local notation "e₀" => signatureChosenCompactDualBasis (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "wt" => signatureChosenCompactWeight (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "coords" => signatureChosenCompactCartanEquiv (Fin ε) (Fin a) (Fin δ) (Fin b) P D hθ hD
local notation "T₀" => signatureChosenPositiveElement (Fin ε) (Fin δ) P D hθ hD
local notation "𝔤" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "J" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "color" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)

variable [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {X : HC.{0} ρP.pair} {μ : CompactType A₀}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)


local notation "E₀" => Basis.ofEquivFun (coords)


open OrdinaryGrading SplitMatrices SignedOrder
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] {r : ℕ}
    (K : ABPTV.CompactRealization A₀) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
    (hc : ∀ t : ℂ ⊗[ℝ] A₀, t*t = t → t = 0 ∨ t = 1)
    (hN : D.HasKillingNorm) (hpos : D.positiveElement = signatureChosenPositiveElement
      (Fin ε) (Fin δ) P D hθ hD)
local notation "L" => ABPTV.inCoordinates ρP X


theorem spin_entries_half (s : PlaneSigns a b ε δ) (i : Fin a ⊕ Fin b) :
    |((e₀).repr (spinRows (s.basis (e₀)) 0 0) i).re| = 1/2 := by
  have e := spin_rows_repr (s.basis (e₀)) 0 0 i
  rw [s.repr] at e
  cases i with
  | inl i =>
    simp only [PlaneSigns.units,Sum.elim_inl,Pi.zero_apply,Nat.cast_zero,zero_add,
      RowSigns.inverse_apply] at e
    split at e <;> simp at e <;>
      first | rw [e]; norm_num | rw [neg_eq_iff_eq_neg.mp e]; norm_num
  | inr i =>
    simp only [PlaneSigns.units,Sum.elim_inr,Pi.zero_apply,Nat.cast_zero,zero_add,
      RowSigns.inverse_apply] at e
    split at e <;> simp at e <;>
      first | rw [e]; norm_num | rw [neg_eq_iff_eq_neg.mp e]; norm_num

include hP hc hN hpos in
theorem lowest_half_type [Nontrivial (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
    (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (R : SpinTorus D (E₀)) (ne : Nonempty (Fin a ⊕ Fin b))
    {χ : Dual ℂ D.h} (hχ : D.IsHighestWeight μ χ)
    (hi : ∀ i, |((e₀).repr χ i).re| = 1/2)
    (hs : CategoryTheory.Simple X) (ho : μ.Occurs (L).coaction) :
    R.Genuine X ∧ D.IsLowest (L).coaction μ := by
  obtain ⟨_,Q',_,⟨C'⟩⟩ := D.fundamental_bottom hN hc hP
  let : Q'.ambientPair.Presentation := ABPTV.leviGroupPresentation Q' C'.levi_isLinearlyReductive
  have hz := signature_half_turn P hθ D Q' C' hD hε hδ R ne
  rcases R.integral_or_genuine hc (fun _ ↦ hz) ((ABPTV.inCoordinates_simple ρP X).mp hs)
      ho hχ with ⟨m,hm⟩|hg
  · let i := Classical.choice ne
    have he := hi i
    change |((E₀).dualBasis.repr χ i).re| = _ at he
    rw [Basis.dualBasis_repr,hm,Complex.intCast_re,← Int.cast_abs] at he
    have hx : 2 * ((|m i| : ℤ) : ℝ) = 1 := by rw [he];norm_num
    have hy : 2 * |m i| = 1 := by exact_mod_cast hx
    omega
  refine ⟨hg,ho,χ,hχ,fun τ ψ ht hψ ↦ ?_⟩
  exact spin_cost_on_types P hθ D hD C' hε hδ hpos hN R hχ hψ hi
    (R.genuine_type hg ho) (R.genuine_type hg ht)

#print axioms spin_entries_half
#print axioms lowest_half_type
end ClassicalFPP.SectionSeven
