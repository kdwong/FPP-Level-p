import ClassicalFPP.SectionFourPlaneDiscreteSeriesUntwistedIdentification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionAlgebra

/-! Simplicity of the two-string module under its joint group--Lie action. -/

noncomputable section

open Matrix Representation Langlands.RealCoveringGroups ClassicalFPP.MatrixNormalization
open scoped Matrix TensorProduct Manifold ContDiff Matrix.Norms.Operator SpecialOrthogonalCayley

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance : CommSemiring ℂ := CommRing.toCommSemiring

private local instance : Semiring (Module.End ℂ planeDiscreteCarrier) :=
  Ring.toSemiring

private local instance planeJointRing {K g : Type*} [Group K]
    [LieRing g] [LieAlgebra ℂ g]
    (ρ : Representation ℂ K planeDiscreteCarrier)
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ planeDiscreteCarrier) :
    Ring (jointActionAlgebra ρ σ) :=
  by
    exact Subalgebra.toRing (jointActionAlgebra ρ σ)

private theorem planeDiscrete_basis_mem_of_invariant
    (k : ℕ) (hk : 0 < k) (S : Submodule ℂ planeDiscreteCarrier)
    (hH : ∀ v ∈ S, planeDiscreteH k v ∈ S)
    (v : planeDiscreteCarrier) (hv : v ∈ S) (i : Bool × ℕ)
    (hi : v i ≠ 0) : planeDiscreteBasis i.1 i.2 ∈ S := by
  classical
  have aux : ∀ m : ℕ, ∀ w : planeDiscreteCarrier,
      w.support.card = m → w ∈ S → w i ≠ 0 →
        planeDiscreteBasis i.1 i.2 ∈ S := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro w hm hw hwi
        by_cases hsingle : w.support ⊆ {i}
        · have hsingle' : w = Finsupp.single i (w i) :=
            Finsupp.support_subset_singleton.mp hsingle
          have hunit : (w i)⁻¹ • w ∈ S := S.smul_mem _ hw
          have hsmul : (w i)⁻¹ • w = Finsupp.single i 1 := by
            calc
              _ = (w i)⁻¹ • Finsupp.single i (w i) :=
                congrArg (fun z : planeDiscreteCarrier => (w i)⁻¹ • z) hsingle'
              _ = _ := by rw [Finsupp.smul_single]; simp [inv_mul_cancel₀ hwi]
          change Finsupp.single i 1 ∈ S
          rw [← hsmul]
          exact hunit
        · obtain ⟨j, hj, hji⟩ := Finset.not_subset.mp hsingle
          have hji : j ≠ i := by simpa using hji
          let u := planeDiscreteH k w - (planeDiscreteWeight k j.1 j.2) • w
          have hu : u ∈ S := S.sub_mem (hH w hw) (S.smul_mem _ hw)
          have hu_apply (a : Bool × ℕ) :
              u a = (planeDiscreteWeight k a.1 a.2 -
                planeDiscreteWeight k j.1 j.2) * w a := by
            rcases a with ⟨s, n⟩
            simp only [u, Finsupp.sub_apply, Finsupp.smul_apply,
              planeDiscreteH_apply, smul_eq_mul]
            ring
          have hweight : planeDiscreteWeight k i.1 i.2 ≠
              planeDiscreteWeight k j.1 j.2 := by
            intro he
            exact hji ((planeDiscreteWeight_injective k hk) he).symm
          have hui : u i ≠ 0 := by
            rw [hu_apply]
            exact mul_ne_zero (sub_ne_zero.mpr hweight) hwi
          have huj : u j = 0 := by rw [hu_apply]; simp
          have hsubset : u.support ⊆ w.support := by
            intro a ha
            by_contra hwa
            have hwa0 : w a = 0 := Finsupp.notMem_support_iff.mp hwa
            have hua0 : u a = 0 := by rw [hu_apply, hwa0, mul_zero]
            exact (Finsupp.mem_support_iff.mp ha) hua0
          have hne : u.support ≠ w.support := by
            intro he
            have hju : j ∈ u.support := he.symm ▸ hj
            exact (Finsupp.mem_support_iff.mp hju) huj
          have hlt : u.support.card < m := by
            rw [← hm]
            exact Finset.card_lt_card
              ((Finset.ssubset_iff_subset_ne).mpr ⟨hsubset, hne⟩)
          exact ih _ hlt u rfl hu hui
  exact aux v.support.card v rfl hv hi

private theorem planeDiscrete_lowest_mem_of_basis
    (k : ℕ) (hk : 0 < k) (S : Submodule ℂ planeDiscreteCarrier)
    (hE : ∀ v ∈ S, planeDiscreteE k v ∈ S)
    (hF : ∀ v ∈ S, planeDiscreteF k v ∈ S)
    (s : Bool) (n : ℕ)
    (hb : planeDiscreteBasis s n ∈ S) : planeDiscreteBasis s 0 ∈ S := by
  induction n with
  | zero => exact hb
  | succ n ih =>
      have hcoeff : -((n + 1 : ℂ) * ((k : ℂ) + n)) •
          planeDiscreteBasis s n ∈ S := by
        cases s with
        | false => simpa only [planeDiscreteE_negative_succ] using hE _ hb
        | true => simpa only [planeDiscreteF_positive_succ] using hF _ hb
      have hkn : (k + n : ℕ) ≠ 0 := by omega
      have hknc : (k : ℂ) + n ≠ 0 := by
        rw [← Nat.cast_add]
        exact_mod_cast hkn
      have hcoef : -((n + 1 : ℂ) * ((k : ℂ) + n)) ≠ 0 := by
        exact neg_ne_zero.mpr (mul_ne_zero (by exact_mod_cast (Nat.succ_ne_zero n)) hknc)
      have hbase : planeDiscreteBasis s n ∈ S := by
        have hx := S.smul_mem (-((n + 1 : ℂ) * ((k : ℂ) + n)))⁻¹ hcoeff
        simpa only [smul_smul, inv_mul_cancel₀ hcoef, one_smul] using hx
      exact ih hbase

/-- A complex subspace invariant under the actual orthogonal group and
complexified Lie algebra is either zero or the entire two-string space. -/
theorem planeDiscrete_jointInvariant_submodule_eq_bot_or_top
    (k : ℕ) (hk : 0 < k) (S : Submodule ℂ planeDiscreteCarrier)
    (hK : ∀ g v, v ∈ S → planeDiscreteCompactAction k hk g v ∈ S)
    (hLie : ∀ Z v, v ∈ S → planeDiscreteActualLieAction k Z v ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  classical
  by_cases hzero : S = ⊥
  · exact Or.inl hzero
  right
  have hH (v : planeDiscreteCarrier) (hv : v ∈ S) : planeDiscreteH k v ∈ S := by
    simpa only [planeDiscreteActualLieAction_H] using hLie planeDiscreteActualH v hv
  have hE (v : planeDiscreteCarrier) (hv : v ∈ S) : planeDiscreteE k v ∈ S := by
    simpa only [planeDiscreteActualLieAction_E] using hLie planeDiscreteActualE v hv
  have hF (v : planeDiscreteCarrier) (hv : v ∈ S) : planeDiscreteF k v ∈ S := by
    simpa only [planeDiscreteActualLieAction_F] using hLie planeDiscreteActualF v hv
  obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hzero
  obtain ⟨i, hi⟩ : ∃ i : Bool × ℕ, v i ≠ 0 := by
    by_contra h
    push Not at h
    apply hvne
    apply Finsupp.ext
    intro i
    simpa using h i
  rcases i with ⟨s, n⟩
  have hb : planeDiscreteBasis s n ∈ S :=
    planeDiscrete_basis_mem_of_invariant k hk S hH v hv (s, n) hi
  have hb0 : planeDiscreteBasis s 0 ∈ S :=
    planeDiscrete_lowest_mem_of_basis k hk S hE hF s n hb
  have hreflect (t : Bool) (m : ℕ) (hm : planeDiscreteBasis t m ∈ S) :
      planeDiscreteBasis (!t) m ∈ S := by
    have hr := hK planeOriginalPlaneReflection (planeDiscreteBasis t m) hm
    rw [planeDiscreteCompactAction_reflection_eq k hk,
      planeDiscreteReflection_basis] at hr
    exact hr
  have hp0 : planeDiscreteBasis true 0 ∈ S := by
    cases s with
    | false => simpa using hreflect false 0 hb0
    | true => exact hb0
  have hm0 : planeDiscreteBasis false 0 ∈ S := by
    cases s with
    | false => exact hb0
    | true => simpa using hreflect true 0 hb0
  have hp (m : ℕ) : planeDiscreteBasis true m ∈ S := by
    induction m with
    | zero => exact hp0
    | succ m ih => simpa only [planeDiscreteE_positive] using hE _ ih
  have hm (m : ℕ) : planeDiscreteBasis false m ∈ S := by
    induction m with
    | zero => exact hm0
    | succ m ih => simpa only [planeDiscreteF_negative] using hF _ ih
  have hall (w : planeDiscreteCarrier) : w ∈ S := by
    induction w using Finsupp.induction_linear with
    | zero => exact S.zero_mem
    | add v w hv hw => exact S.add_mem hv hw
    | single i c =>
        rcases i with ⟨t, m⟩
        have hbm : planeDiscreteBasis t m ∈ S := by
          cases t with
          | false => exact hm m
          | true => exact hp m
        simpa [planeDiscreteBasis] using S.smul_mem c hbm
  exact top_unique (fun w _ => hall w)

/-- The constructed two-string space is simple under the algebra generated
by its orthogonal-group and complexified Lie-algebra actions. -/
theorem planeDiscrete_jointAction_simple (k : ℕ) (hk : 0 < k) :
    IsSimpleModule
      (jointActionAlgebra (planeDiscreteCompactAction k hk)
        (planeDiscreteActualLieAction k)) planeDiscreteCarrier := by
  apply (isSimpleModule_jointActionModule_iff
    (planeDiscreteCompactAction k hk) (planeDiscreteActualLieAction k)).mpr
  intro S hK hLie
  apply planeDiscrete_jointInvariant_submodule_eq_bot_or_top k hk S
  · simpa only [algebraActionRepresentation_jointActionCompactHom] using hK
  · change ∀ Z v, v ∈ S → planeDiscreteActualLieAction k Z v ∈ S at hLie
    exact hLie

/-- Simplicity in the untwisted matrix realization used in the plane
transition. -/
theorem planeDiscrete_untwisted_jointAction_simple (k : ℕ) (hk : 0 < k) :
    letI : LieRingModule planeLie planeDiscreteCarrier :=
      LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    letI : LieModule ℂ planeLie planeDiscreteCarrier :=
      LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    IsSimpleModule
      (jointActionAlgebra (planeDiscreteCompactAction k hk)
        ((planeUntwistedAction (D := planeDiscreteCarrier)).comp
          (generalLinearMatrixLieEquiv (I := Fin 2)).toLieHom))
      planeDiscreteCarrier := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  rw [planeDiscreteActualLieAction_eq_untwisted k]
  exact planeDiscrete_jointAction_simple k hk

end ClassicalFPP.SectionFour.RealPlane
