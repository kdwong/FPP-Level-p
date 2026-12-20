import ClassicalFPP.SectionFourPlaneDiscreteSeriesUniversalStrings

/-! Lie-algebra comparison of the concrete and abstract plane strings. -/

noncomputable section

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing
set_option linter.style.haveILetI false

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
  [LieRingModule planeLie D] [LieModule ℂ planeLie D]

omit [LieRingModule planeLie D] [LieModule ℂ planeLie D] in
private theorem planeAbstractMap_ext
    {f g : planeDiscreteCarrier →ₗ[ℂ] D}
    (h : ∀ s n, f (planeDiscreteBasis s n) =
      g (planeDiscreteBasis s n)) : f = g := by
  apply Finsupp.lhom_ext
  rintro ⟨s, n⟩ c
  change f (Finsupp.single (s, n) c) =
    g (Finsupp.single (s, n) c)
  rw [← Finsupp.smul_single_one (s, n) c, map_smul, map_smul]
  exact congrArg (fun z : D ↦ c • z) (h s n)

private theorem planeNegativeString_next (w : D) (n : ℕ) :
    ⁅planeF, planeNegativeString w n⁆ =
      planeNegativeString w (n + 1) := by
  simp [planeNegativeString, pow_succ', Module.End.mul_apply,
    LieModule.toEnd_apply_apply]

theorem planeAbstractStringMap_H (k : ℕ) (vp vm : D)
    (hvpH : ⁅planeH, vp⁆ = (k : ℂ) • vp)
    (hvm0 : vm ≠ 0)
    (hvmH : ⁅planeH, vm⁆ = -(k : ℂ) • vm)
    (hvmE : ⁅planeE, vm⁆ = 0) :
    (planeAbstractStringMap vp vm).comp (planeDiscreteH k) =
      (LieModule.toEnd ℂ planeLie D planeH).comp
        (planeAbstractStringMap vp vm) := by
  apply planeAbstractMap_ext
  intro s n
  simp only [LinearMap.comp_apply, planeDiscreteH_basis,
    map_smul, planeAbstractStringMap_basis]
  cases s with
  | false =>
    change planeDiscreteWeight k false n • planeNegativeString vm n =
      ⁅planeH, planeNegativeString vm n⁆
    simpa [planeDiscreteWeight] using
      (planeNegativeString_weight k vm hvm0 hvmH hvmE n).symm
  | true =>
    change planeDiscreteWeight k true n • planePositiveString vp n =
      ⁅planeH, planePositiveString vp n⁆
    simpa [planeDiscreteWeight] using
      (planePositiveString_weight k vp hvpH n).symm

theorem planeAbstractStringMap_E (k : ℕ) (vp vm : D)
    (hvm0 : vm ≠ 0)
    (hvmH : ⁅planeH, vm⁆ = -(k : ℂ) • vm)
    (hvmE : ⁅planeE, vm⁆ = 0) :
    (planeAbstractStringMap vp vm).comp (planeDiscreteE k) =
      (LieModule.toEnd ℂ planeLie D planeE).comp
        (planeAbstractStringMap vp vm) := by
  apply planeAbstractMap_ext
  intro s n
  cases s with
  | true =>
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      planeDiscreteE_positive, planeAbstractStringMap_basis,
      planeAbstractStringMap_basis]
    rfl
  | false =>
    cases n with
    | zero =>
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        planeDiscreteE_negative_zero, map_zero,
        planeAbstractStringMap_basis]
      simpa [planeAbstractString, planeNegativeString] using hvmE.symm
    | succ n =>
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        planeDiscreteE_negative_succ, map_smul,
        planeAbstractStringMap_basis,
        planeAbstractStringMap_basis]
      change _ = ⁅planeE, planeNegativeString vm (n + 1)⁆
      exact (planeNegativeString_raising k vm hvm0 hvmH hvmE n).symm

theorem planeAbstractStringMap_F (k : ℕ) (vp vm : D)
    (hvpH : ⁅planeH, vp⁆ = (k : ℂ) • vp)
    (hvpF : ⁅planeF, vp⁆ = 0) :
    (planeAbstractStringMap vp vm).comp (planeDiscreteF k) =
      (LieModule.toEnd ℂ planeLie D planeF).comp
        (planeAbstractStringMap vp vm) := by
  apply planeAbstractMap_ext
  intro s n
  cases s with
  | false =>
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      planeDiscreteF_negative, planeAbstractStringMap_basis,
      planeAbstractStringMap_basis]
    change planeNegativeString vm (n + 1) =
      ⁅planeF, planeNegativeString vm n⁆
    exact (planeNegativeString_next vm n).symm
  | true =>
    cases n with
    | zero =>
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        planeDiscreteF_positive_zero, map_zero,
        planeAbstractStringMap_basis]
      simpa [planeAbstractString, planePositiveString] using hvpF.symm
    | succ n =>
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        planeDiscreteF_positive_succ, map_smul,
        planeAbstractStringMap_basis,
        planeAbstractStringMap_basis]
      change _ = ⁅planeF, planePositiveString vp (n + 1)⁆
      exact (planePositiveString_lowering k vp hvpH hvpF n).symm

/-- The string map intertwines the complete complex derived plane Lie
algebra. -/
theorem planeAbstractStringMap_lie (k : ℕ) (vp vm : D)
    (hvpH : ⁅planeH, vp⁆ = (k : ℂ) • vp)
    (hvpF : ⁅planeF, vp⁆ = 0)
    (hvm0 : vm ≠ 0)
    (hvmH : ⁅planeH, vm⁆ = -(k : ℂ) • vm)
    (hvmE : ⁅planeE, vm⁆ = 0)
    (X : planeLie) (v : planeDiscreteCarrier) :
    planeAbstractStringMap vp vm (planeDiscreteLieAction k X v) =
      ⁅X, planeAbstractStringMap vp vm v⁆ := by
  let M := planeAbstractStringMap vp vm
  have hE : M (planeDiscreteE k v) = ⁅planeE, M v⁆ := by
    exact LinearMap.congr_fun
      (planeAbstractStringMap_E k vp vm hvm0 hvmH hvmE) v
  have hF : M (planeDiscreteF k v) = ⁅planeF, M v⁆ := by
    exact LinearMap.congr_fun
      (planeAbstractStringMap_F k vp vm hvpH hvpF) v
  have hH : M (planeDiscreteH k v) = ⁅planeH, M v⁆ := by
    exact LinearMap.congr_fun
      (planeAbstractStringMap_H k vp vm hvpH hvm0 hvmH hvmE) v
  have hmem : X ∈ plane_sl2.toLieSubalgebra ℂ := by
    rw [plane_sl2_spans]
    trivial
  obtain ⟨a, b, c, hX⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hmem
  rw [plane_sl2.lie_e_f] at hX
  subst X
  simp only [map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, add_lie, smul_lie,
    planeDiscreteLieAction_E, planeDiscreteLieAction_F,
    planeDiscreteLieAction_H]
  change a • M (planeDiscreteE k v) +
      b • M (planeDiscreteF k v) +
      c • M (planeDiscreteH k v) =
    a • ⁅planeE, M v⁆ + b • ⁅planeF, M v⁆ + c • ⁅planeH, M v⁆
  rw [hE, hF, hH]

/-- The map determined by the two primitive vectors is a homomorphism
of modules over the derived plane Lie algebra. -/
def planeAbstractLieHom (k : ℕ) (vp vm : D)
    (hvpH : ⁅planeH, vp⁆ = (k : ℂ) • vp)
    (hvpF : ⁅planeF, vp⁆ = 0)
    (hvm0 : vm ≠ 0)
    (hvmH : ⁅planeH, vm⁆ = -(k : ℂ) • vm)
    (hvmE : ⁅planeE, vm⁆ = 0) :
    letI : LieRingModule planeLie planeDiscreteCarrier :=
      LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    letI : LieModule ℂ planeLie planeDiscreteCarrier :=
      LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    planeDiscreteCarrier →ₗ⁅ℂ, planeLie⁆ D := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  exact { toLinearMap := planeAbstractStringMap vp vm
          map_lie' := by
            intro X v
            exact planeAbstractStringMap_lie k vp vm
              hvpH hvpF hvm0 hvmH hvmE X v }

/-- If the two primitive vectors generate the abstract plane module,
the string map is bijective. -/
theorem planeAbstractLieHom_bijective (k : ℕ) (hk : 0 < k)
    (vp vm : D)
    (hvp0 : vp ≠ 0)
    (hvpH : ⁅planeH, vp⁆ = (k : ℂ) • vp)
    (hvpF : ⁅planeF, vp⁆ = 0)
    (hvm0 : vm ≠ 0)
    (hvmH : ⁅planeH, vm⁆ = -(k : ℂ) • vm)
    (hvmE : ⁅planeE, vm⁆ = 0)
    (hspan : LieSubmodule.lieSpan ℂ planeLie
      ({vp, vm} : Set D) = ⊤) :
    Function.Bijective
      (planeAbstractLieHom k vp vm hvpH hvpF hvm0 hvmH hvmE) := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  let f := planeAbstractLieHom k vp vm hvpH hvpF hvm0 hvmH hvmE
  constructor
  · exact planeAbstractStringMap_injective k hk vp vm
      hvp0 hvpH hvpF hvm0 hvmH hvmE
  · have hle : LieSubmodule.lieSpan ℂ planeLie
        ({vp, vm} : Set D) ≤ f.range := by
      apply LieSubmodule.lieSpan_le.mpr
      rintro w (rfl | hw)
      · change ∃ u, f u = w
        refine ⟨planeDiscreteBasis true 0, ?_⟩
        change planeAbstractStringMap w vm (planeDiscreteBasis true 0) = w
        rw [planeAbstractStringMap_basis]
        rfl
      · obtain rfl := Set.mem_singleton_iff.mp hw
        change ∃ u, f u = w
        refine ⟨planeDiscreteBasis false 0, ?_⟩
        change planeAbstractStringMap vp w (planeDiscreteBasis false 0) = w
        rw [planeAbstractStringMap_basis]
        simp [planeAbstractString, planeNegativeString]
    have hrange : f.range = ⊤ := by
      rw [hspan] at hle
      exact top_unique hle
    exact (LieModuleHom.range_eq_top f).mp hrange

/-- A jointly generated plane module with the stated primitive vectors is
isomorphic to the concrete two-string module as a derived Lie module. -/
def planeAbstractLieEquiv (k : ℕ) (hk : 0 < k)
    (vp vm : D)
    (hvp0 : vp ≠ 0)
    (hvpH : ⁅planeH, vp⁆ = (k : ℂ) • vp)
    (hvpF : ⁅planeF, vp⁆ = 0)
    (hvm0 : vm ≠ 0)
    (hvmH : ⁅planeH, vm⁆ = -(k : ℂ) • vm)
    (hvmE : ⁅planeE, vm⁆ = 0)
    (hspan : LieSubmodule.lieSpan ℂ planeLie
      ({vp, vm} : Set D) = ⊤) :
    letI : LieRingModule planeLie planeDiscreteCarrier :=
      LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    letI : LieModule ℂ planeLie planeDiscreteCarrier :=
      LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
    planeDiscreteCarrier ≃ₗ⁅ℂ, planeLie⁆ D := by
  letI : LieRingModule planeLie planeDiscreteCarrier :=
    LieRingModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  letI : LieModule ℂ planeLie planeDiscreteCarrier :=
    LieModule.compLieHom planeDiscreteCarrier (planeDiscreteLieAction k)
  let f := planeAbstractLieHom k vp vm hvpH hvpF hvm0 hvmH hvmE
  let e : planeDiscreteCarrier ≃ₗ[ℂ] D :=
    LinearEquiv.ofBijective f.toLinearMap
      (planeAbstractLieHom_bijective k hk vp vm hvp0 hvpH hvpF
        hvm0 hvmH hvmE hspan)
  exact { f with
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv }


end ClassicalFPP.SectionFour.RealPlane
