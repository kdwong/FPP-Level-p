import AlgebraicFPP.StarInterval
import ClassicalFPP.SectionEightFineParabolic
import ClassicalFPP.SectionEightFineSymmetry

/-! The fine Cartan parameter on the interval has opposite deviations
on every nonzero content fibre. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.DiagonalChamber
open SectionSix ABPTV RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  {n d : ℕ} {t : ℤ} [Nontrivial (Fin n)] {C : StarCoordinates D n}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}

local notation "S" => Sites.ofWeight m hm hp
variable (T : DiagonalChamber C (Sites.ofWeight m hm hp).shifted) (hD : D.HasKillingNorm)
  (L : Longest (Sites.ofWeight m hm hp) d t) (hd : d < n)
  (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
  (hP : P.AdjointDefinedOverReal)
local notation "Qᵢ" => T.parabolic hD L hd
local notation "Uᵢ" => T.bottom hD L hd hK hP
variable [(T.parabolic hD L hd).ambientPair.Presentation]
  {X : HC.{0} R.pair} {μ : CompactType A} (hX : Simple X)
  (hl : D.IsLowestJoint R X.obj.toJointRepresentation μ)
  (hw : D.IsHighestWeight μ (C.weight m))

local notation "Iᵢ" => T.input hD L hd hK hP hX hl hw
local notation "Zᵢ" => T.selected hD L hd hK hP hX hl hw

theorem sites_order : StrictAnti (S).val := by
  intro i j hij
  have h := Sites.shifted_strict hm hp hij
  unfold Sites.shifted at h
  exact_mod_cast (show ((S).val j : ℝ) < (S).val i by linarith)

theorem content_symmetry :
    let ψ := (Uᵢ).fineParameter (Iᵢ) (ABPTV.theorem23 P)
    SymmetricDifferences (S).content (fun i ↦
      C.oriented (S) (ψ.comp (Uᵢ).includeCompact) i - (S).content i) := by
  obtain ⟨b,hb,hn,hc,hg⟩ := T.signed_weight hD L hd hK hP
  let Q := (Uᵢ).projectedParameterParabolic b hb hn
  let V := (Uᵢ).atWeight b hb hn
  let J := (Uᵢ).onGrading b hb hn (Iᵢ) hc
  let Z := V.selectedAtFineParameter J (ABPTV.theorem23 P)
  have hZ : Z.parameter + Q.rhoU = (Uᵢ).fineParameter (Iᵢ) (ABPTV.theorem23 P) :=
    (V.selected_parameter_shift J (ABPTV.theorem23 P)).trans
      ((Uᵢ).fineParameter_onGrading (Iᵢ) (ABPTV.theorem23 P) b hb hn hc)
  have he := C.shifted_lowest_at_component V Z.lowestWeight hm hp Z.weight_shift
  have hs := C.fine_symmetry V (S) hg Z.lowestWeight (sites_order (hm := hm) (hp := hp))
    he Z.inducing Z.lowestType Z.lowest.1 Z.lowest.2.1 Z.parameter Z.character
  rw [hZ] at hs
  exact hs

end ClassicalFPP.SectionEight.DiagonalChamber
