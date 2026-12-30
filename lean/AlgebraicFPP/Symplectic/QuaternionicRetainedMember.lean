import AlgebraicFPP.Symplectic.QuaternionicIdentityConstituent
import AlgebraicFPP.Symplectic.QuaternionicWholeFactor
import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.ExternalQuaternionicParameters
import ClassicalFPP.SectionFiveTailAxes

/-! Identification of the retained constituent before the choice of a deformation. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t

variable {p q : ℕ} (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)

  (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
  (μ : CompactType (quaternionicCompactProductCoordinateAlgebra p q)) (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData p q).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction μ)
  (hμ : (originalQuaternionicCompactWeightData p q).IsHighestWeight μ
    (originalQuaternionicRowWeight p q α β))
  (h23 : ABPTV.Theorem23Statement (originalQuaternionicSymplecticCartanPair p q))
  {u w : ℕ} {γ : Weight u} {η : Weight w} (o : TailOrder α β γ η)

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation TauCeti.GeneralLinear.coordinateHopfAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem CartanData.Lines.nonnegative {s m : ℕ} {f : CartanData} {k : Weight s} {x : Fin s → ℝ}
    (lines : f.Lines k m x) (i : Fin s) : 0 ≤ x i := by
  apply f.dominant (((k i : ℝ) + 1)/2, x i)
  rw [lines.2.2]
  exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩

local notation "ho" => o.bounds hα hβ
local notation "a" => zeroLength γ
local notation "s" => retainedRank η (a)
local notation "m" => (a) - (s)
local notation "ht" => (retainedRank_bounds (ho).2.1 (ho).2.2).2.2
local notation "lam" => tailWeight η (ht)
local notation "c" => quaternionicContentCoordinates α β

local notation "leftBound" =>
  (Nat.add_sub_of_le (retainedRank_bounds (ho).2.1 (ho).2.2).2.1).le.trans (zeroLength_le γ)
local notation "tailAxes" => o.axes (leftBound) (ht)

theorem CartanData.Lines.empty_cartan {s₀ m₀ : ℕ} {f : CartanData} {k : Weight s₀}
    {x : Fin s₀ → ℝ} (hl : f.Lines k m₀ x) (he : s₀ + m₀ = 0) : f.cartan = 0 := by
  obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero.mp he
  simp [CartanData.cartan,hl.1,hl.2.1,hl.2.2,fixedCoordinates]

private theorem retained_base :
    Restricts (tailAxes) (originalQuaternionicRowWeight p q α β)
      (originalQuaternionicRowWeight ((s)+(m)) (s) 0 (lam)) := by
  have base := o.base (leftBound) (ht)
  have hz : tailWeight γ (leftBound) = 0 := by
    funext j
    have he : (s)+(m) = (a) := Nat.add_sub_of_le (retainedRank_bounds (ho).2.1 (ho).2.2).2.1
    exact (zero_iff_tail (ho).1 _).mpr (by dsimp [tailIndex]; omega)
  rw [hz] at base
  exact base

include hX hlow hμ in
/-- The simple module afforded by the retained axes has the prescribed
intrinsic parameter. For positive rank it is the actual zero factor
of the selected Levi, including the case of the whole group. -/
theorem retained_inducing_member
    (hord : OrdinaryCorrespondenceStatement)
    {f : CartanData} (hf : HasFineRows α β hα hβ X f) (rows : f.Rows (c))
    (x : Fin (s) → ℝ)
    (lines : ((f.restrict (retainedSet γ η)).orient o.swapped).Lines (lam) (m) x)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra ((s)+(m)) (s)))
    (hδ : (originalQuaternionicCompactWeightData ((s)+(m)) (s)).IsHighestWeight δ
      (originalQuaternionicRowWeight ((s)+(m)) (s) 0 (lam))) :
    ∃ J : Representations.{0} (P[(s)+(m),s]).pairCoordinates,
      HasQuaternionicParameter (p := (s)+(m)) (q := s) J
        ((f.restrict (retainedSet γ η)).orient o.swapped) ∧
      (∃ w, J.IsSubquotient (quaternionicChamberStandardModule (s) (m) (lam) x w)) ∧
      δ.Occurs J.coaction ∧
      (0 < (s)+(m) → ZeroFactor X μ (originalQuaternionicRowWeight p q α β) h23 (tailAxes) J) := by
  let S := retainedSet γ η
  have hb := retainedRank_bounds (ho).2.1 (ho).2.2
  have eq : (s) + (m) = (a) := Nat.add_sub_of_le hb.2.1
  have ha := eq.le.trans (zeroLength_le γ)
  rcases Nat.eq_zero_or_pos ((s) + (m)) with hn | hn
  · have hk := retained_weight_bound (ho).2.1 (ho).2.2
    obtain ⟨J,hJ,hs,hocc,_⟩ := identity_constituent (s) (m) (lam) x hk.1 hk.2 δ hδ
    refine ⟨J,⟨hJ,Or.inl ⟨by omega,lines.empty_cartan hn⟩⟩,
      ⟨quaternionicIdentityChamber (s),?_⟩,hocc,fun h ↦ False.elim (h.ne hn.symm)⟩
    rw [identity_chamber_standard]
    exact hs
  let j₀ : Fin ((s) + (m)) := ⟨0, hn⟩
  let i₀ := o.axes ha (ht) (.inl j₀)
  have base := retained_base α β hα hβ o
  obtain ⟨J, param, factor⟩ :=
    factor_at_axes α β hα hβ i₀ X μ hX hlow hμ hf rows h23 S (retainedSet_lower γ η)
    o.swapped (o.axes ha (ht)) (o.ordered ha (ht))
    (o.axes_range (ho).1 (ho).2.1 (ho).2.2 ha (ht) eq rfl) (.inl j₀) 0 (lam) δ base hδ
  have sub := hord param lines.1 lines.2.1 (lam) x
    lines.nonnegative lines.2.2
  exact ⟨J,param,sub,(factor.positions hlow hμ hδ base).1,fun _ ↦ factor⟩

include hX hlow hμ in
/-- The prescribed lowest type selects an irreducible constituent of the
ordinary series with precisely the exponents attached to the retained
pairs. The assertion also applies when there are no retained axes. -/
theorem retained_factor_of_lines
    (hord : OrdinaryCorrespondenceStatement)
    {f : CartanData} (hf : HasFineRows α β hα hβ X f) (rows : f.Rows (c))
    (x : Fin (s) → ℝ)
    (lines : ((f.restrict (retainedSet γ η)).orient o.swapped).Lines (lam) (m) x) :
    HasRetainedFactor α β hα hβ X μ h23 o x := by
  intro δ hδ
  obtain ⟨J,param,sub,occ,hfactor⟩ :=
    retained_inducing_member α β hα hβ X μ hX hlow hμ h23 o hord hf rows x lines δ hδ
  refine ⟨J,param.1,sub,occ,?_⟩
  intro hs σ τ _ hw _
  have hb := retainedRank_bounds (ho).2.1 (ho).2.2
  have ha := leftBound
  have base := retained_base α β hα hβ o
  have pos := ((hfactor (hs.trans_le (Nat.le_add_right _ (m)))).positions hlow hμ hδ base).2
  let i : Fin ((s) + (m)) := ⟨0, by omega⟩
  have changes := o.change ha (ht) (.inl i) σ
  have first : tailIndex ha i = tailIndex (zeroLength_le γ) ⟨0, hs.trans_le hb.2.1⟩ :=
    Fin.ext (by dsimp [tailIndex, i]; omega)
  simp only [Sum.map_inl, first] at changes
  refine pos τ _ _ hw ?_ changes.2
  intro k
  have ed := originalQuaternionicRowWeight_add_signedShift ((s) + (m)) (s) 0 (lam) (.inl i) σ
  simp only [Pi.zero_apply, Nat.cast_zero, minusculeRowWeight, zero_smul, Finset.sum_const_zero,
    zero_add] at ed
  exact (congrArg₂ (· + ·) (base k) (changes.1 k)).trans (DFunLike.congr_fun ed _)

include hX hlow hμ in
/-- Proposition 5.2, identification of the residual member of the Levi
datum for arbitrary real infinitesimal character. -/
theorem retained_member
    (hord : OrdinaryCorrespondenceStatement)
    {f : CartanData} (hf : HasFineRows α β hα hβ X f) (rows : f.Rows (c)) :
    ∃ x : Fin (s) → ℝ, ((f.restrict (retainedSet γ η)).orient o.swapped).Lines (lam) (m) x ∧
      (∀ i, 0 ≤ x i) ∧ HasRetainedFactor α β hα hβ X μ h23 o x := by
  let S := retainedSet γ η
  obtain ⟨x, hx⟩ := retained_lines (ho).1 (ho).2.1 (ho).2.2 (o.rows rows)
  have lines : ((f.restrict S).orient o.swapped).Lines (lam) (m) x := by
    rw [show (f.restrict S).orient o.swapped = (f.orient o.swapped).restrict S by
      cases o.swapped <;> rfl]
    exact hx
  exact ⟨x,lines,lines.nonnegative,
    retained_factor_of_lines α β hα hβ X μ hX hlow hμ h23 o hord hf rows x lines⟩

end ClassicalFPP.SectionFive
