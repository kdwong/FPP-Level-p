import ClassicalFPP.OrdinaryCartanCoefficientCharacter
import ClassicalFPP.SectionFourOrdinaryPlaneCartanFunctional
import ClassicalFPP.SectionFourOrdinaryQuotientCharacter
import ClassicalFPP.SectionFourOrdinaryFactorExponents

/-! The infinitesimal parameter for the prescribed ordinary plane and line quotient. -/

noncomputable section

open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.OrdinaryInduction
open scoped Classical TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (η : Fin n → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "P" => centralOriginalOrdinaryLeviPair s hs hpos η hη hlen hform
local notation "C" => centralLinearLeviCoordinates s hs hpos η hη hlen hform
local notation "F" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "I" => LinearLeviPlaneIndices (F)
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "h" => centralCommonCartan s hs

variable (J : SRV.InductionGeometry
    (centralOriginalCartanGeometry s hs hpos η hη hlen hform)
    (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
    (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η))

private local instance (priority := high)
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) : J.leviPair.Presentation :=
  J.leviPresentation

private local instance (priority := high)
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T) : J.cartanPair.Presentation :=
  J.cartanPresentation

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option allowUnsafeReducibility true in
attribute [local reducible] OrdinaryInduction.ComparisonData.ordinaryFrom

local notation "N" => J.data.outer

/-- The shifted parameter on the common Cartan is the continuous
split parameter plus one signed half-difference on each discrete plane. -/
def centralOrdinaryPlaneInfinitesimalParameter
    (ν : Module.Dual ℂ (G).splitSpace) (ε : Fin s → Bool) : Module.Dual ℂ h :=
  let z (k : Fin n) := (LinearMap.proj k).comp (centralCommonCartanCoordinates s hs).toLinearMap
  let a := centralOrdinaryPlaneAxis hs
  ν.comp (J.splitProjection.comp (h).incl.toLinearMap) +
    (1 / 2 : ℂ) • ∑ q : Fin s,
      if ε q then z (a q) - z (a q).rev else z (a q).rev - z (a q)

/-- Evaluation of the plane infinitesimal parameter in common Cartan coordinates. -/
theorem centralOrdinaryPlaneInfinitesimalParameter_apply
    (ν : Module.Dual ℂ (G).splitSpace) (ε : Fin s → Bool) (H : h) :
    let z := centralCommonCartanCoordinates s hs H
    let a := centralOrdinaryPlaneAxis hs
    centralOrdinaryPlaneInfinitesimalParameter hs hpos η hη hlen hform J ν ε H =
      ν (J.splitProjection H.val) + (1 / 2 : ℂ) * ∑ q : Fin s,
        if ε q then z (a q) - z (a q).rev else z (a q).rev - z (a q) := by
  simp only [centralOrdinaryPlaneInfinitesimalParameter, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply]
  apply congrArg (fun t : ℂ ↦ ν (J.splitProjection H.val) + (1 / 2 : ℂ) * t)
  apply Finset.sum_congr rfl
  intro q _
  cases ε q <;> rfl

/-- The real infinitesimal coordinates of an ordinary discrete plane
are its common inducing exponent plus and minus one half, in the
order determined by the orientation. -/
theorem centralOrdinaryPlaneInfinitesimalParameter_plane
    (ν : Module.Dual ℂ (G).splitSpace) (ε : Fin s → Bool) (q : Fin s) :
    let a := centralOrdinaryPlaneAxis hs q
    let z := centralCommonCartanCoordinates s hs
    let lam := centralOrdinaryPlaneInfinitesimalParameter hs hpos η hη hlen hform J ν ε
    let t := centralOrdinaryFactorExponent hs hpos η hη hlen hform ν
      (centralLinearLeviPlaneEquiv s hs hpos hlen q).val
    let d := if ε q then (1 / 2 : ℝ) else -1 / 2
    (lam (z.symm (Pi.single a 1))).re = t + d ∧
      (lam (z.symm (Pi.single a.rev 1))).re = t - d := by
  intro a z lam t d
  let A := centralOrdinaryPlaneAxis hs
  have hlow (p : Fin s) : (A p).val < s := p.isLt
  have hhigh (p : Fin s) : ¬ (A p).rev.val < s := centralOrdinaryPlaneAxis_rev_not_lt hs p
  have hcross (p k : Fin s) : (A p).rev ≠ A k := fun he ↦ hhigh p (he.symm ▸ hlow k)
  have hinj : Function.Injective A := fun p k he ↦ Fin.ext (congrArg (fun i : Fin n ↦ i.val) he)
  have hsums (i : Fin n) (hi : i = a ∨ i = a.rev) :
      (∑ p : Fin s, if ε p then (Pi.single i 1 : Fin n → ℂ) (A p) - (Pi.single i 1 : Fin n → ℂ) (A p).rev
        else (Pi.single i 1 : Fin n → ℂ) (A p).rev - (Pi.single i 1 : Fin n → ℂ) (A p)) =
      if ε q then (Pi.single i 1 : Fin n → ℂ) a - (Pi.single i 1 : Fin n → ℂ) a.rev
        else (Pi.single i 1 : Fin n → ℂ) a.rev - (Pi.single i 1 : Fin n → ℂ) a := by
    apply Finset.sum_eq_single q
    · intro p _ hp
      have h₁ : A p ≠ a := fun he ↦ hp (hinj he)
      have h₂ : (A p).rev ≠ a.rev := fun he ↦ h₁ (Fin.rev_injective he)
      rcases hi with rfl | rfl
      · simp [Pi.single_eq_of_ne h₁, Pi.single_eq_of_ne (show (A p).rev ≠ a from hcross p q)]
      · simp [Pi.single_eq_of_ne h₂, Pi.single_eq_of_ne (show A p ≠ a.rev from Ne.symm (hcross q p))]
    · simp
  have he (i : Fin n) (hi : i = a ∨ i = a.rev) :
      lam (z.symm (Pi.single i 1)) =
        ν (J.splitProjection (z.symm (Pi.single i 1)).val) +
        (1 / 2 : ℂ) * (if ε q then (Pi.single i 1 : Fin n → ℂ) a - (Pi.single i 1 : Fin n → ℂ) a.rev
          else (Pi.single i 1 : Fin n → ℂ) a.rev - (Pi.single i 1 : Fin n → ℂ) a) := by
    rw [centralOrdinaryPlaneInfinitesimalParameter_apply hs hpos η hη hlen hform J,
      LinearEquiv.apply_symm_apply, hsums i hi]
  have haxis : (centralLinearLeviPlaneEquiv s hs hpos hlen q).val.val < s := q.isLt
  obtain ⟨ha, hb⟩ := centralOrdinaryParameterRow_plane hs hpos η hη hlen hform J ν
    (centralLinearLeviPlaneEquiv s hs hpos hlen q).val haxis
  have ha' : (ν (J.splitProjection (z.symm (Pi.single a 1)).val)).re = t := by
    simp only [t, centralOrdinaryFactorExponent, if_pos haxis]
    exact ha
  have hb' : (ν (J.splitProjection (z.symm (Pi.single a.rev 1)).val)).re = t := by
    simp only [t, centralOrdinaryFactorExponent, if_pos haxis]
    exact hb
  constructor
  · rw [he a (Or.inl rfl), Complex.add_re, ha']
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show a.rev ≠ a from hcross q q)]
    cases heps : ε q <;> norm_num [d, heps]
  · rw [he a.rev (Or.inr rfl), Complex.add_re, hb']
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show a ≠ a.rev from Ne.symm (hcross q q))]
    cases heps : ε q <;> norm_num [d, heps, sub_eq_add_neg]

/-- The infinitesimal coordinate on an unpaired line is its inducing
exponent in every refined chamber. -/
theorem centralOrdinaryPlaneInfinitesimalParameter_line
    (ν : Module.Dual ℂ (G).splitSpace) (ε : Fin s → Bool)
    (q : centralOrdinaryLineIndices (n := n) s) :
    let i := signOrdinaryLineAxis s hs q
    let z := centralCommonCartanCoordinates s hs
    let lam := centralOrdinaryPlaneInfinitesimalParameter hs hpos η hη hlen hform J ν ε
    (lam (z.symm (Pi.single i 1))).re =
      centralOrdinaryFactorExponent hs hpos η hη hlen hform ν q.val := by
  intro i z lam
  let a := centralOrdinaryPlaneAxis hs
  have hlo : s ≤ i.val := q.property
  have hhi : i.val < n - s := q.val.isLt
  have hsum : (∑ p : Fin s, if ε p then (Pi.single i 1 : Fin n → ℂ) (a p) - (Pi.single i 1 : Fin n → ℂ) (a p).rev
      else (Pi.single i 1 : Fin n → ℂ) (a p).rev - (Pi.single i 1 : Fin n → ℂ) (a p)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have ha : (a p).val < s := p.isLt
    have hb : n - s ≤ (a p).rev.val := by rw [Fin.val_rev]; omega
    have hne : a p ≠ i := fun he ↦ (not_lt_of_ge hlo) (he ▸ ha)
    have hne' : (a p).rev ≠ i := fun he ↦ (not_le_of_gt hhi) (he ▸ hb)
    simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne']
  rw [centralOrdinaryPlaneInfinitesimalParameter_apply hs hpos η hη hlen hform J,
    LinearEquiv.apply_symm_apply, hsum, mul_zero, add_zero]
  simp only [i, centralOrdinaryFactorExponent, if_neg (not_lt_of_ge q.property), div_one]
  exact centralOrdinaryParameterRow_line hs hpos η hη hlen hform J ν q

/-- Every surjective image of the given ordinary induction has this character. -/
private abbrev OrdinaryQuotientCharacter
    {B D E l k a : Type} [CommRing B] [HopfAlgebra ℂ B]
    [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
    [LieRing l] [LieAlgebra ℂ l] [LieRing k] [LieAlgebra ℂ k]
    [AddCommGroup a] [Module ℂ a]
    {Q : ProperThetaStableParabolic (originalSymplecticCartanPair n) B} [Q.ambientPair.Presentation]
    {M : GKCoordinates D l} [M.Presentation] {K : GKCoordinates E k} [K.Presentation]
    (data : ComparisonData Q M K a) (Z : Representations.{0} M) (ν : Module.Dual ℂ a)
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ)
    : Prop :=
  ∀ {X : Representations.{0} (originalSymplecticCartanPair n).pairCoordinates}
    (q : data.ordinaryFrom Z ν ⟶ X), Function.Surjective (Representations.linearMap q) →
    HasInfinitesimalCharacter X.action χ

private theorem ordinaryFrom_quotient_character
    {B D E l k a : Type} [CommRing B] [HopfAlgebra ℂ B]
    [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
    [LieRing l] [LieAlgebra ℂ l] [LieRing k] [LieAlgebra ℂ k]
    [AddCommGroup a] [Module ℂ a]
    {Q : ProperThetaStableParabolic (originalSymplecticCartanPair n) B} [Q.ambientPair.Presentation]
    {M : GKCoordinates D l} [M.Presentation] {K : GKCoordinates E k} [K.Presentation]
    (data : ComparisonData Q M K a) (Z : Representations.{0} M) (ν : Module.Dual ℂ a)
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ)
    (hind : HasInfinitesimalCharacter (EnvelopingCoinduction.action
      data.outer.parabolicData.parabolic
      (pairCharacterTwist (data.outerSplit.character ν) (data.outer.inflationFunctor.obj Z)).action) χ) :
    OrdinaryQuotientCharacter (n := n) data Z ν χ := by
  exact fun {X} ↦ originalOrdinaryQuotient_hasInfinitesimalCharacter n (L := M) data.outer
    (data.outerSplit.character ν) Z (χ := χ) (X := X) hind

/-- Once the Harish--Chandra evaluations in the refined chambers
have been identified with a single character, the actual prescribed
quotient has that character. The Cartan eigenvalues, the positive
root equations, and separation are supplied by the inducing tensor. -/
theorem centralOrdinaryPlaneQuotient_hasInfinitesimalCharacter
    {Z : Representations.{0} J.leviPair} {γ : GroupLike ℂ O}
    (R : DiscretePlaneTensorRealization Z (fun _ : I ↦ 2)
      (LinearLeviCoordinates.plane (F) (P) (C)) (C).compact γ)
    (ν : Module.Dual ℂ (G).splitSpace)
    (H₀ : (Fin s → Bool) → h)
    (hreg : ∀ ε (β : (h).root), (β.1 (H₀ ε)).re ≠ 0)
    (hn : ∀ ε, positiveRootSubalgebra h (H₀ ε) ≤ (N).parabolicData.parabolic)
    (hsign : ∀ ε (β : (h).root), 0 < (β.1 (H₀ ε)).re ↔
      0 < (β.1 J.ordinaryGrading).re ∨ (β.1 J.ordinaryGrading).re = 0 ∧
        0 < (β.1 (centralOrdinaryPlaneOrientation hs ε)).re)
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] ℂ)
    (hχ : ∀ ε, (PositiveCartan.mk h (H₀ ε) (hreg ε)).centralCharacter
      (centralOrdinaryPlaneInfinitesimalParameter hs hpos η hη hlen hform J ν ε) = χ) :
    OrdinaryQuotientCharacter (n := n) J.data Z ν χ := by
  let W := pairCharacterTwist (J.data.outerSplit.character ν) ((N).inflationFunctor.obj Z)
  let e := centralLinearLeviPlaneEquiv s hs hpos hlen
  let C₀ (ε : Fin s → Bool) : PositiveCartan g := PositiveCartan.mk h (H₀ ε) (hreg ε)
  let lam := centralOrdinaryPlaneInfinitesimalParameter hs hpos η hη hlen hform J ν
  let f (ε : Fin s → Bool) := R.lowestCoefficient (ε ∘ e.symm)
  refine fun {X} ↦ ordinaryFrom_quotient_character (n := n) (M := J.leviPair) J.data Z ν χ ?_ (X := X)
  refine EnvelopingCoinduction.hasInfinitesimalCharacter_of_cartan_functionals
    (N).parabolicData.parabolic W.action C₀ lam
    (fun _ ↦ (G).cartan_le_ordinaryLevi.trans J.levi_le_outer) hn f ?_ ?_ χ hχ ?_
  · intro ε H v
    have hparam := centralOrdinaryPlaneInfinitesimalParameter_apply hs hpos η hη hlen hform J ν ε H
    have hw := centralOrdinary_normalizedLowestCoefficient_refinedCartan hs hpos η hη hlen hform
      J R ε ν (H₀ ε) (hreg ε) (hsign ε) H v
    exact hw.trans (congrArg (fun t : ℂ ↦ (t + (C₀ ε).rho H) * f ε v) hparam.symm)
  · intro ε X v
    exact centralOrdinary_normalizedLowestCoefficient_positive hs hpos η hη hlen hform
      J R ε ν (H₀ ε) (hn ε) (hsign ε) X v
  · exact centralOrdinary_normalizedLowestCoefficients_separate hs hpos η hη hlen hform J R ν

end ClassicalFPP.SectionFour
