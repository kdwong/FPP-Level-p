import ClassicalFPP.SectionFourPlaneLevi
import ClassicalFPP.SectionFourPlaneLowestCircle
import TauCeti.Algebra.Lie.Sl2.Basic

/-! The algebraic weight strings of the real-plane discrete series.
For `k ≥ 2`, the two strings have circle weights `k+2n` and `-k-2n`.
The three endomorphisms below realize the actual plane `sl₂` triple;
the compact-group action is established separately. -/

noncomputable section

open scoped BigOperators
set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The algebraic direct sum of the positive and negative discrete-series
weight strings. -/
abbrev planeDiscreteCarrier := (Bool × ℕ) →₀ ℂ

def planeDiscreteBasis (s : Bool) (n : ℕ) : planeDiscreteCarrier :=
  Finsupp.single (s, n) 1

def planeDiscreteWeight (k : ℕ) (s : Bool) (n : ℕ) : ℂ :=
  if s then (k : ℂ) + 2 * (n : ℂ) else -((k : ℂ) + 2 * (n : ℂ))

/-- The compact Cartan operator on the two weight strings. -/
def planeDiscreteH (k : ℕ) : Module.End ℂ planeDiscreteCarrier :=
  Finsupp.linearCombination ℂ (fun i =>
    planeDiscreteWeight k i.1 i.2 • planeDiscreteBasis i.1 i.2)

/-- Raising operator on the positive string and lowering operator on the
negative string. -/
def planeDiscreteE (k : ℕ) : Module.End ℂ planeDiscreteCarrier :=
  Finsupp.linearCombination ℂ (fun i =>
    match i with
    | (true, n) => planeDiscreteBasis true (n + 1)
    | (false, 0) => 0
    | (false, n + 1) =>
        -((n + 1 : ℂ) * ((k : ℂ) + n)) • planeDiscreteBasis false n)

/-- Lowering operator on the positive string and raising operator on the
negative string. -/
def planeDiscreteF (k : ℕ) : Module.End ℂ planeDiscreteCarrier :=
  Finsupp.linearCombination ℂ (fun i =>
    match i with
    | (false, n) => planeDiscreteBasis false (n + 1)
    | (true, 0) => 0
    | (true, n + 1) =>
        -((n + 1 : ℂ) * ((k : ℂ) + n)) • planeDiscreteBasis true n)

@[simp] theorem planeDiscreteH_basis (k : ℕ) (s : Bool) (n : ℕ) :
    planeDiscreteH k (planeDiscreteBasis s n) =
      planeDiscreteWeight k s n • planeDiscreteBasis s n := by
  simp [planeDiscreteH, planeDiscreteBasis]

@[simp] theorem planeDiscreteE_positive (k n : ℕ) :
    planeDiscreteE k (planeDiscreteBasis true n) =
      planeDiscreteBasis true (n + 1) := by
  simp [planeDiscreteE, planeDiscreteBasis]

@[simp] theorem planeDiscreteF_negative (k n : ℕ) :
    planeDiscreteF k (planeDiscreteBasis false n) =
      planeDiscreteBasis false (n + 1) := by
  simp [planeDiscreteF, planeDiscreteBasis]

@[simp] theorem planeDiscreteF_positive_zero (k : ℕ) :
    planeDiscreteF k (planeDiscreteBasis true 0) = 0 := by
  simp [planeDiscreteF, planeDiscreteBasis]

@[simp] theorem planeDiscreteE_negative_zero (k : ℕ) :
    planeDiscreteE k (planeDiscreteBasis false 0) = 0 := by
  simp [planeDiscreteE, planeDiscreteBasis]

@[simp] theorem planeDiscreteF_positive_succ (k n : ℕ) :
    planeDiscreteF k (planeDiscreteBasis true (n + 1)) =
      -((n + 1 : ℂ) * ((k : ℂ) + n)) • planeDiscreteBasis true n := by
  simp [planeDiscreteF, planeDiscreteBasis]

@[simp] theorem planeDiscreteE_negative_succ (k n : ℕ) :
    planeDiscreteE k (planeDiscreteBasis false (n + 1)) =
      -((n + 1 : ℂ) * ((k : ℂ) + n)) • planeDiscreteBasis false n := by
  simp [planeDiscreteE, planeDiscreteBasis]

private theorem planeDiscreteEnd_ext
    {A B : Module.End ℂ planeDiscreteCarrier}
    (h : ∀ s n, A (planeDiscreteBasis s n) = B (planeDiscreteBasis s n)) :
    A = B := by
  apply Finsupp.lhom_ext
  rintro ⟨s, n⟩ c
  have he := congrArg (fun v : planeDiscreteCarrier => c • v) (h s n)
  change A (Finsupp.single (s, n) c) = B (Finsupp.single (s, n) c)
  rw [← Finsupp.smul_single_one (s, n) c, map_smul, map_smul]
  exact he

/-- The Cartan and raising operators satisfy the first `sl₂` relation. -/
theorem planeDiscreteH_E (k : ℕ) :
    (planeDiscreteH k).comp (planeDiscreteE k) -
      (planeDiscreteE k).comp (planeDiscreteH k) =
        (2 : ℂ) • planeDiscreteE k := by
  apply planeDiscreteEnd_ext
  intro s n
  cases s with
  | false =>
    cases n with
    | zero => simp [LinearMap.sub_apply, LinearMap.comp_apply]
    | succ n =>
      simp [LinearMap.sub_apply, LinearMap.comp_apply,
        planeDiscreteWeight, smul_smul]
      simp only [← neg_smul, ← add_smul]
      congr 1
      ring
  | true =>
    simp [LinearMap.sub_apply, LinearMap.comp_apply,
      planeDiscreteWeight]
    rw [← sub_smul]
    congr 1
    ring

/-- The Cartan and lowering operators satisfy the second `sl₂` relation. -/
theorem planeDiscreteH_F (k : ℕ) :
    (planeDiscreteH k).comp (planeDiscreteF k) -
      (planeDiscreteF k).comp (planeDiscreteH k) =
        -(2 : ℂ) • planeDiscreteF k := by
  apply planeDiscreteEnd_ext
  intro s n
  cases s with
  | true =>
    cases n with
    | zero => simp [LinearMap.sub_apply, LinearMap.comp_apply]
    | succ n =>
      simp [LinearMap.sub_apply, LinearMap.comp_apply,
        planeDiscreteWeight, smul_smul]
      simp only [← neg_smul, ← add_smul]
      congr 1
      ring
  | false =>
    simp [LinearMap.sub_apply, LinearMap.comp_apply,
      planeDiscreteWeight]
    rw [← sub_smul, ← neg_smul]
    congr 1
    ring

/-- The raising and lowering operators have commutator `H`. -/
theorem planeDiscreteE_F (k : ℕ) :
    (planeDiscreteE k).comp (planeDiscreteF k) -
      (planeDiscreteF k).comp (planeDiscreteE k) =
        planeDiscreteH k := by
  apply planeDiscreteEnd_ext
  intro s n
  cases s with
  | false =>
    cases n with
    | zero =>
      simp [LinearMap.sub_apply, LinearMap.comp_apply, planeDiscreteWeight]
    | succ n =>
      simp [LinearMap.sub_apply, LinearMap.comp_apply,
        planeDiscreteWeight]
      simp only [← neg_smul, ← add_smul]
      congr 1
      ring

  | true =>
    cases n with
    | zero =>
      simp [LinearMap.sub_apply, LinearMap.comp_apply, planeDiscreteWeight]
    | succ n =>
      simp [LinearMap.sub_apply, LinearMap.comp_apply,
        planeDiscreteWeight]
      simp only [← neg_smul, ← add_smul]
      congr 1
      ring

/-- The action of the actual traceless plane Lie algebra on the two weight
strings. The chosen basis sends `planeE`, `planeF`, and `planeH` to their
corresponding ladder operators. -/
def planeDiscreteLieAction (k : ℕ) :
    planeLie →ₗ⁅ℂ⁆ Module.End ℂ planeDiscreteCarrier :=
  TauCeti.lieHomOfSl2Basis
    (TauCeti.basisOfIsSl2Triple plane_sl2 plane_sl2_spans)
    (by simpa using plane_sl2.lie_e_f)
    (by simpa using plane_sl2.lie_h_e_smul ℂ)
    (by simpa using plane_sl2.lie_lie_smul_f ℂ)
    (planeDiscreteE k) (planeDiscreteF k) (planeDiscreteH k)
    (by simpa only [Ring.lie_def, Module.End.mul_eq_comp] using planeDiscreteE_F k)
    (by simpa only [Ring.lie_def, Module.End.mul_eq_comp] using planeDiscreteH_E k)
    (by rw [← neg_smul]; simpa only [Ring.lie_def, Module.End.mul_eq_comp] using planeDiscreteH_F k)

private theorem planeDiscreteLieAction_basis (k : ℕ) (i : Fin 3) :
    planeDiscreteLieAction k
        (TauCeti.basisOfIsSl2Triple plane_sl2 plane_sl2_spans i) =
      ![planeDiscreteE k, planeDiscreteF k, planeDiscreteH k] i := by
  change (TauCeti.basisOfIsSl2Triple plane_sl2 plane_sl2_spans).constr ℂ
      ![planeDiscreteE k, planeDiscreteF k, planeDiscreteH k]
      (TauCeti.basisOfIsSl2Triple plane_sl2 plane_sl2_spans i) = _
  simp

@[simp] theorem planeDiscreteLieAction_H (k : ℕ) :
    planeDiscreteLieAction k planeH = planeDiscreteH k := by
  simpa using planeDiscreteLieAction_basis k 2

@[simp] theorem planeDiscreteLieAction_E (k : ℕ) :
    planeDiscreteLieAction k planeE = planeDiscreteE k := by
  simpa using planeDiscreteLieAction_basis k 0

@[simp] theorem planeDiscreteLieAction_F (k : ℕ) :
    planeDiscreteLieAction k planeF = planeDiscreteF k := by
  simpa using planeDiscreteLieAction_basis k 1
theorem planeDiscreteH_apply (k : ℕ) (v : planeDiscreteCarrier)
    (s : Bool) (n : ℕ) :
    (planeDiscreteH k v) (s, n) =
      planeDiscreteWeight k s n * v (s, n) := by
  classical
  simp only [planeDiscreteH, Finsupp.linearCombination_apply,
    Finsupp.sum_apply, planeDiscreteBasis, smul_eq_mul, Finsupp.smul_single]
  rw [Finsupp.sum_eq_single (s, n)]
  · simp [mul_comm]
  · intro a _ ha
    exact Finsupp.single_eq_of_ne' ha
  · simp

private theorem planeDiscreteWeight_ne_middle (k n : ℕ) (s : Bool)
    (a : ℤ) (ha₁ : -(k : ℤ) < a) (ha₂ : a < (k : ℤ)) :
    planeDiscreteWeight k s n ≠ (a : ℂ) := by
  cases s with
  | false =>
    simp only [planeDiscreteWeight, Bool.false_eq_true, if_false]
    intro he
    have h : -((k : ℤ) + 2 * (n : ℤ)) = a := by exact_mod_cast he
    omega
  | true =>
    simp only [planeDiscreteWeight, if_true]
    intro he
    have h : (k : ℤ) + 2 * (n : ℤ) = a := by exact_mod_cast he
    omega

/-- No integral Cartan weight occurs strictly between the two lowest
absolute weights `-k` and `k`. -/
theorem planeDiscrete_no_middle_weight (k : ℕ) (a : ℤ)
    (ha₁ : -(k : ℤ) < a) (ha₂ : a < (k : ℤ))
    (v : planeDiscreteCarrier)
    (hv : planeDiscreteH k v = (a : ℂ) • v) : v = 0 := by
  apply Finsupp.ext
  intro ⟨s, n⟩
  have he := congrArg (fun w : planeDiscreteCarrier => w (s, n)) hv
  rw [planeDiscreteH_apply] at he
  change planeDiscreteWeight k s n * v (s, n) = (a : ℂ) * v (s, n) at he
  have hn := planeDiscreteWeight_ne_middle k n s a ha₁ ha₂
  have hz : v (s, n) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hn)
    calc
      (planeDiscreteWeight k s n - (a : ℂ)) * v (s, n) =
          planeDiscreteWeight k s n * v (s, n) - (a : ℂ) * v (s, n) := by ring
      _ = 0 := sub_eq_zero.mpr he
  exact hz

/-- The positive lowest weight occurs in the algebraic model. -/
theorem planeDiscrete_positive_lowest (k : ℕ) :
    ∃ v : planeDiscreteCarrier, v ≠ 0 ∧
      planeDiscreteH k v = (k : ℂ) • v := by
  refine ⟨planeDiscreteBasis true 0, ?_, ?_⟩
  · simp [planeDiscreteBasis]
  · simpa [planeDiscreteWeight] using planeDiscreteH_basis k true 0

/-- The negative lowest absolute weight occurs in the algebraic model. -/
theorem planeDiscrete_negative_lowest (k : ℕ) :
    ∃ v : planeDiscreteCarrier, v ≠ 0 ∧
      planeDiscreteH k v = -(k : ℂ) • v := by
  refine ⟨planeDiscreteBasis false 0, ?_, ?_⟩
  · simp [planeDiscreteBasis]
  · simpa [planeDiscreteWeight] using planeDiscreteH_basis k false 0

/-- Reflection interchanges the positive and negative weight strings. -/
def planeDiscreteReflection : Module.End ℂ planeDiscreteCarrier :=
  Finsupp.linearCombination ℂ (fun i => planeDiscreteBasis (!i.1) i.2)

@[simp] theorem planeDiscreteReflection_basis (s : Bool) (n : ℕ) :
    planeDiscreteReflection (planeDiscreteBasis s n) =
      planeDiscreteBasis (!s) n := by
  simp [planeDiscreteReflection, planeDiscreteBasis]

theorem planeDiscreteReflection_involutive :
    planeDiscreteReflection.comp planeDiscreteReflection =
      LinearMap.id := by
  apply planeDiscreteEnd_ext
  intro s n
  simp [LinearMap.comp_apply]

theorem planeDiscreteReflection_H (k : ℕ) :
    planeDiscreteReflection.comp (planeDiscreteH k) =
      -(planeDiscreteH k).comp planeDiscreteReflection := by
  apply planeDiscreteEnd_ext
  intro s n
  cases s <;>
    simp [LinearMap.comp_apply, planeDiscreteWeight, neg_smul, add_smul]

theorem planeDiscreteReflection_E (k : ℕ) :
    planeDiscreteReflection.comp (planeDiscreteE k) =
      (planeDiscreteF k).comp planeDiscreteReflection := by
  apply planeDiscreteEnd_ext
  intro s n
  cases s with
  | false =>
    cases n <;> simp [LinearMap.comp_apply]
  | true =>
    simp [LinearMap.comp_apply]

theorem planeDiscreteReflection_F (k : ℕ) :
    planeDiscreteReflection.comp (planeDiscreteF k) =
      (planeDiscreteE k).comp planeDiscreteReflection := by
  apply planeDiscreteEnd_ext
  intro s n
  cases s with
  | false =>
    simp [LinearMap.comp_apply]
  | true =>
    cases n <;> simp [LinearMap.comp_apply]

/-- The Lie algebra action has least absolute integral circle weight `k`.
This assertion concerns the derived plane action; the orthogonal group action
will be supplied separately. -/
theorem planeDiscrete_hasLowestPlaneCircleWeight (k : ℕ) :
    letI : LieRingModule planeLie planeDiscreteCarrier :=
      LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    letI : LieModule ℂ planeLie planeDiscreteCarrier :=
      LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    HasLowestPlaneCircleWeight (D := planeDiscreteCarrier) k := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  have hH (v : planeDiscreteCarrier) :
      ⁅planeH, v⁆ = planeDiscreteH k v := by
    rw [LieRingModule.compLieHom_apply, planeDiscreteLieAction_H, Module.End.lie_apply]
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv, he⟩ := planeDiscrete_positive_lowest k
    exact ⟨v, hv, by rw [hH]; exact he⟩
  · intro a ha₁ ha₂ v hv
    apply planeDiscrete_no_middle_weight k a ha₁ ha₂ v
    rw [← hH]
    exact hv

/-- The two lowest vectors generate both strings under the actual plane
Lie algebra. -/
theorem planeDiscrete_lowest_lieSpan (k : ℕ) :
    letI : LieRingModule planeLie planeDiscreteCarrier :=
      LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    letI : LieModule ℂ planeLie planeDiscreteCarrier :=
      LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    LieSubmodule.lieSpan ℂ planeLie
      ({planeDiscreteBasis true 0, planeDiscreteBasis false 0} :
        Set planeDiscreteCarrier) = ⊤ := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  let N := LieSubmodule.lieSpan ℂ planeLie
    ({planeDiscreteBasis true 0, planeDiscreteBasis false 0} : Set planeDiscreteCarrier)
  have hact (X : planeLie) (v : planeDiscreteCarrier) :
      ⁅X, v⁆ = planeDiscreteLieAction k X v := by
    rw [LieRingModule.compLieHom_apply, Module.End.lie_apply]
  have hp (n : ℕ) : planeDiscreteBasis true n ∈ N := by
    induction n with
    | zero => exact LieSubmodule.subset_lieSpan (Set.mem_insert _ _)
    | succ n ih =>
      have he : ⁅planeE, planeDiscreteBasis true n⁆ ∈ N := N.lie_mem ih
      simpa [hact] using he
  have hm (n : ℕ) : planeDiscreteBasis false n ∈ N := by
    induction n with
    | zero =>
      exact LieSubmodule.subset_lieSpan
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    | succ n ih =>
      have hf : ⁅planeF, planeDiscreteBasis false n⁆ ∈ N := N.lie_mem ih
      simpa [hact] using hf
  have hall (v : planeDiscreteCarrier) : v ∈ N := by
    induction v using Finsupp.induction_linear with
    | zero => exact N.zero_mem
    | add v w hv hw => exact N.add_mem hv hw
    | single i c =>
      rcases i with ⟨s, n⟩
      have hb : planeDiscreteBasis s n ∈ N := by
        cases s with
        | false => exact hm n
        | true => exact hp n
      simpa [planeDiscreteBasis] using N.smul_mem c hb
  exact top_unique (fun v _ => hall v)

end ClassicalFPP.SectionFour.RealPlane
