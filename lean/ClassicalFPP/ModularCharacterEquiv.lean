import ClassicalFPP.ProductModularCharacter
import Mathlib.Topology.Homeomorph.Lemmas
import ClassicalFPP.RetainedSplitExtensionModular

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

open MeasureTheory Langlands.RealCoveringGroups
open scoped NNReal

namespace ClassicalFPP.NormalizedParabolic

variable {G H : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H]

theorem modularCharacter_equiv (e : G ≃ₜ* H) (g : G) :
    Measure.modularCharacter (e g) = Measure.modularCharacter g := by
  borelize G H
  let μ : Measure G := Measure.haar
  let ν : Measure H := Measure.map e μ
  letI : ν.IsHaarMeasure := e.isHaarMeasure_map μ
  have he : Measurable (e : G → H) := e.continuous.measurable
  have hm : Measure.map (· * e g) ν = Measure.modularCharacterFun g • ν := by
    calc
      _ = Measure.map e (Measure.map (· * g) μ) := by
        change Measure.map (· * e g) (Measure.map e μ) = _
        rw [Measure.map_map (measurable_mul_const (e g)) he,
          Measure.map_map he (measurable_mul_const g)]
        congr 1
        funext x
        exact (e.map_mul x g).symm
      _ = _ := by rw [Measure.map_right_mul_eq_modularCharacterFun_smul, Measure.map_smul]
  change Measure.modularCharacterFun (e g) = Measure.modularCharacterFun g
  rw [Measure.modularCharacterFun_eq_haarScalarFactor ν]
  simp only [hm, Measure.haarScalarFactor_smul, Measure.haarScalarFactor_self,
    smul_eq_mul, mul_one]

theorem halfModularCharacter_equiv (e : G ≃ₜ* H) (g : G) :
    (halfModularCharacter (e g) : ℂˣ) = halfModularCharacter g := by
  apply Units.ext
  simp only [halfModularCharacter_coe, modularCharacter_equiv]

section SplitExtension

/-- The modular character of a finite product restricts on an individual
factor to its own modular character. -/
theorem halfModularCharacter_pi_mulSingle
    {I : Type*} [Fintype I] [DecidableEq I]
    {G : I → Type*} [∀ j, Group (G j)] [∀ j, TopologicalSpace (G j)]
    [∀ j, IsTopologicalGroup (G j)] [∀ j, LocallyCompactSpace (G j)]
    [∀ j, T2Space (G j)] [∀ j, SecondCountableTopology (G j)]
    (i : I) (g : G i) :
    (halfModularCharacter (Pi.mulSingle i g) : ℂˣ) = halfModularCharacter g := by
  let e : (∀ j, G j) ≃ₜ* (G i × ∀ j : {j // j ≠ i}, G j) :=
    { toHomeomorph := Homeomorph.piSplitAt i G
      map_mul' := fun _ _ ↦ rfl }
  have he : e (Pi.mulSingle i g) = (g, 1) := by
    apply Prod.ext
    · exact Pi.mulSingle_eq_same i g
    · funext j
      exact Pi.mulSingle_eq_of_ne j.property g
  rw [← halfModularCharacter_equiv e, he, halfModularCharacter_prod, map_one, mul_one]

/-- Restricting a split extension to the inverse image of a subgroup of
the quotient leaves its normal-group Haar factor unchanged. Hence the
ratio of the two half-modular characters on the section is the ratio of
the half-modular characters of the two quotients. -/
theorem halfModularCharacter_split_comap
    {N P L : Type*} [Group N] [Group P] [Group L]
    [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace L]
    [IsTopologicalGroup N] [IsTopologicalGroup P] [IsTopologicalGroup L]
    [T2Space N] [T2Space L] [LocallyCompactSpace N] [LocallyCompactSpace P] [LocallyCompactSpace L]
    [SecondCountableTopology N] [SecondCountableTopology L]
    (i : N →* P) (j : L →* P) (r : P →* L)
    (hi : ∀ n, r (i n) = 1) (hj : Function.LeftInverse r j)
    (E : N × L ≃ₜ P) (hE : ∀ n l, E (n, l) = i n * j l)
    (a : L → N ≃ₜ* N) (ha : ∀ l n, j l * i n = i (a l n) * j l)
    (D : Subgroup L) [LocallyCompactSpace D] [LocallyCompactSpace (D.comap r)] (d : D) :
    let B := D.comap r
    let jD : D →* B := (j.comp D.subtype).codRestrict B (fun l ↦ by
      change r (j l.val) ∈ D
      rw [hj]
      exact l.property)
    (halfModularCharacter (jD d) : ℂˣ) * halfModularCharacter d.val =
      halfModularCharacter (j d.val) * halfModularCharacter d := by
  intro B jD
  let iD : N →* B := i.codRestrict B (fun n ↦ by
    change r (i n) ∈ D
    rw [hi]
    exact D.one_mem)
  have hER (p : N × L) : r (E p) = p.2 := by
    rw [hE p.1 p.2, map_mul, hi, hj, one_mul]
  let lift : N × D ≃ₜ {p : N × L // p.2 ∈ D} :=
    { toFun := fun p ↦ ⟨(p.1, p.2.val), p.2.property⟩
      invFun := fun p ↦ (p.val.1, ⟨p.val.2, p.property⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
  let F : N × D ≃ₜ B := lift.trans (E.subtype (fun p ↦ by
    change p.2 ∈ D ↔ r (E p) ∈ D
    rw [hER]))
  have hF (n : N) (l : D) : F (n,l) = iD n * jD l :=
    Subtype.ext (hE n l.val)
  have hcomm (l : D) (n : N) : jD l * iD n = iD (a l.val n) * jD l :=
    Subtype.ext (ha l.val n)
  letI : SecondCountableTopology ↥D := TopologicalSpace.Subtype.secondCountableTopology _
  borelize N L P (↥D) (↥B)
  have hBig := modularCharacter_eq_haarChar_mul_of_split i j E hE a ha d.val
  have hSmall := modularCharacter_eq_haarChar_mul_of_split iD jD F hF (fun l : D ↦ a l.val) hcomm d
  have hprod : Measure.modularCharacter (jD d) * Measure.modularCharacter d.val =
      Measure.modularCharacter (j d.val) * Measure.modularCharacter d := by
    rw [hSmall, hBig]
    ac_rfl
  apply Units.ext
  simpa only [halfModularCharacter_coe, Units.val_mul, NNReal.coe_mul,
    Real.sqrt_mul (NNReal.coe_nonneg _), Complex.ofReal_mul] using
      congrArg (fun t : ℝ≥0 ↦ (Real.sqrt t : ℂ)) hprod

end SplitExtension

end ClassicalFPP.NormalizedParabolic
